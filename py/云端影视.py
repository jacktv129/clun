# -*- coding: utf-8 -*-
# by @嗷呜
import re
import sys
import threading
import requests
# ---- pure-python Crypto fallback (AES/ARC4/RSA/hash/padding subset) ----
import hashlib as _hashlib
import os as _os

_SBOX = []
_INV_SBOX = []
def _init_sbox():
    if _SBOX:
        return
    p = q = 1
    sbox = [0] * 256
    while True:
        p = p ^ ((p << 1) & 0xFF) ^ (0x1B if p & 0x80 else 0)
        q ^= (q << 1) & 0xFF; q ^= (q << 2) & 0xFF; q ^= (q << 4) & 0xFF
        q &= 0xFF
        if q & 0x80:
            q ^= 0x09
        q &= 0xFF
        x = q
        s = x
        for _ in range(4):
            x = ((x << 1) | (x >> 7)) & 0xFF
            s ^= x
        s ^= 0x63
        sbox[p] = s & 0xFF
        if p == 1:
            break
    sbox[0] = 0x63
    _SBOX.extend(sbox)
    inv = [0] * 256
    for i, v in enumerate(sbox):
        inv[v] = i
    _INV_SBOX.extend(inv)

def _xtime(a):
    return ((a << 1) ^ (0x1B if a & 0x80 else 0)) & 0xFF

def _gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = _xtime(a); b >>= 1
    return r

_RCON = [1,2,4,8,16,32,64,128,27,54,108,216,171,77,154]

class _AESCore:
    def __init__(self, key):
        _init_sbox()
        if len(key) not in (16, 24, 32):
            raise ValueError('Invalid AES key length')
        self.Nk = len(key) // 4
        self.Nr = self.Nk + 6
        w = [list(key[4*i:4*i+4]) for i in range(self.Nk)]
        for i in range(self.Nk, 4 * (self.Nr + 1)):
            t = list(w[i-1])
            if i % self.Nk == 0:
                t = [_SBOX[t[1]] ^ _RCON[i//self.Nk - 1], _SBOX[t[2]], _SBOX[t[3]], _SBOX[t[0]]]
            elif self.Nk > 6 and i % self.Nk == 4:
                t = [_SBOX[b] for b in t]
            w.append([w[i-self.Nk][j] ^ t[j] for j in range(4)])
        self.w = w
    def _add_rk(self, s, rnd):
        for c in range(4):
            for r in range(4):
                s[c*4+r] ^= self.w[rnd*4+c][r]
    def encrypt_block(self, blk):
        s = list(blk)
        self._add_rk(s, 0)
        for rnd in range(1, self.Nr):
            s = [_SBOX[b] for b in s]
            s = [s[((c+r) % 4)*4 + r] for c in range(4) for r in range(4)]
            out = [0]*16
            for c in range(4):
                a = s[c*4:c*4+4]
                out[c*4+0] = _gmul(a[0],2) ^ _gmul(a[1],3) ^ a[2] ^ a[3]
                out[c*4+1] = a[0] ^ _gmul(a[1],2) ^ _gmul(a[2],3) ^ a[3]
                out[c*4+2] = a[0] ^ a[1] ^ _gmul(a[2],2) ^ _gmul(a[3],3)
                out[c*4+3] = _gmul(a[0],3) ^ a[1] ^ a[2] ^ _gmul(a[3],2)
            s = out
            self._add_rk(s, rnd)
        s = [_SBOX[b] for b in s]
        s = [s[((c+r) % 4)*4 + r] for c in range(4) for r in range(4)]
        self._add_rk(s, self.Nr)
        return bytes(s)
    def decrypt_block(self, blk):
        s = list(blk)
        self._add_rk(s, self.Nr)
        for rnd in range(self.Nr - 1, 0, -1):
            s = [s[((c-r) % 4)*4 + r] for c in range(4) for r in range(4)]
            s = [_INV_SBOX[b] for b in s]
            self._add_rk(s, rnd)
            out = [0]*16
            for c in range(4):
                a = s[c*4:c*4+4]
                out[c*4+0] = _gmul(a[0],14) ^ _gmul(a[1],11) ^ _gmul(a[2],13) ^ _gmul(a[3],9)
                out[c*4+1] = _gmul(a[0],9) ^ _gmul(a[1],14) ^ _gmul(a[2],11) ^ _gmul(a[3],13)
                out[c*4+2] = _gmul(a[0],13) ^ _gmul(a[1],9) ^ _gmul(a[2],14) ^ _gmul(a[3],11)
                out[c*4+3] = _gmul(a[0],11) ^ _gmul(a[1],13) ^ _gmul(a[2],9) ^ _gmul(a[3],14)
            s = out
        s = [s[((c-r) % 4)*4 + r] for c in range(4) for r in range(4)]
        s = [_INV_SBOX[b] for b in s]
        self._add_rk(s, 0)
        return bytes(s)

class _AESCipher:
    def __init__(self, key, mode, iv=None, nonce=None, initial_value=None):
        self.core = _AESCore(key); self.mode = mode
        self.iv = iv or b'\x00'*16
        self.nonce = nonce or b''
        self.initial_value = initial_value
    def encrypt(self, data):
        return self._crypt(data, True)
    def decrypt(self, data):
        return self._crypt(data, False)
    def _crypt(self, data, enc):
        mode = self.mode
        if mode == _AESShim.MODE_ECB:
            fn = self.core.encrypt_block if enc else self.core.decrypt_block
            return b''.join(fn(data[i:i+16]) for i in range(0, len(data), 16))
        if mode == _AESShim.MODE_CBC:
            out, prev = [], self.iv
            for i in range(0, len(data), 16):
                blk = data[i:i+16]
                if enc:
                    x = bytes(a ^ b for a, b in zip(blk, prev))
                    prev = self.core.encrypt_block(x); out.append(prev)
                else:
                    dec = self.core.decrypt_block(blk)
                    out.append(bytes(a ^ b for a, b in zip(dec, prev))); prev = blk
            return b''.join(out)
        if mode == _AESShim.MODE_CTR:
            if self.initial_value is not None:
                counter = int.from_bytes(self.nonce + (self.initial_value.to_bytes(16-len(self.nonce), 'big') if isinstance(self.initial_value, int) else self.initial_value), 'big')
            else:
                counter = int.from_bytes((self.nonce + b'\x00'*(16-len(self.nonce))), 'big')
            out = []
            for i in range(0, len(data), 16):
                ks = self.core.encrypt_block(counter.to_bytes(16, 'big'))
                blk = data[i:i+16]
                out.append(bytes(a ^ b for a, b in zip(blk, ks)))
                counter += 1
            return b''.join(out)
        if mode == _AESShim.MODE_CFB:
            out, prev = [], self.iv
            for i in range(0, len(data), 16):
                ks = self.core.encrypt_block(prev)
                blk = data[i:i+16]
                res = bytes(a ^ b for a, b in zip(blk, ks))
                out.append(res)
                prev = res if enc else blk
                if len(prev) < 16:
                    prev = prev + ks[len(prev):]
            return b''.join(out)
        raise ValueError('unsupported AES mode %s' % mode)

class _AESShim:
    MODE_ECB = 1; MODE_CBC = 2; MODE_CFB = 3; MODE_OFB = 5; MODE_CTR = 6
    block_size = 16
    @staticmethod
    def new(key, mode, iv=None, **kw):
        if isinstance(key, str):
            key = key.encode()
        return _AESCipher(key, mode, iv=iv if iv is not None else kw.get('IV'), nonce=kw.get('nonce'), initial_value=kw.get('initial_value'))

class _ARC4Shim:
    @staticmethod
    def new(key, drop=0):
        class C:
            def __init__(self, key):
                S = list(range(256)); j = 0
                for i in range(256):
                    j = (j + S[i] + key[i % len(key)]) & 0xFF
                    S[i], S[j] = S[j], S[i]
                self.S = S; self.i = 0; self.j = 0
            def _byte(self):
                self.i = (self.i + 1) & 0xFF
                self.j = (self.j + self.S[self.i]) & 0xFF
                self.S[self.i], self.S[self.j] = self.S[self.j], self.S[self.i]
                return self.S[(self.S[self.i] + self.S[self.j]) & 0xFF]
            def encrypt(self, data):
                return bytes(b ^ self._byte() for b in data)
            decrypt = encrypt
        c = C(key if isinstance(key, bytes) else key.encode())
        for _ in range(drop):
            c._byte()
        return c

def _pad(data, block_size=16, style='pkcs7'):
    n = block_size - (len(data) % block_size)
    return data + bytes([n]) * n

def _unpad(data, block_size=16, style='pkcs7'):
    if not data:
        return data
    n = data[-1]
    if n < 1 or n > block_size or data[-n:] != bytes([n]) * n:
        raise ValueError('bad padding')
    return data[:-n]

class _HashShim:
    def __init__(self, name):
        self._h = _hashlib.new(name)
    def update(self, data):
        self._h.update(data); return self
    def digest(self):
        return self._h.digest()
    def hexdigest(self):
        return self._h.hexdigest()
    def copy(self):
        h = _HashShim.__new__(_HashShim); h._h = self._h.copy(); return h

class _MD5Shim:
    @staticmethod
    def new(data=b''):
        h = _HashShim('md5')
        if data:
            h.update(data)
        return h

class _SHA1Shim:
    @staticmethod
    def new(data=b''):
        h = _HashShim('sha1')
        if data:
            h.update(data)
        return h

# RSA PKCS#1 v1.5, DER parsing for SPKI / PKCS1 public / PKCS1 private
def _der_read(buf, pos):
    tag = buf[pos]; pos += 1
    ln = buf[pos]; pos += 1
    if ln & 0x80:
        nb = ln & 0x7F
        ln = int.from_bytes(buf[pos:pos+nb], 'big'); pos += nb
    return tag, buf[pos:pos+ln], pos + ln

def _der_ints(seq):
    out, pos = [], 0
    while pos < len(seq):
        tag, val, pos = _der_read(seq, pos)
        if tag == 0x02:
            out.append(int.from_bytes(val, 'big'))
        elif tag == 0x30:
            out.extend(_der_ints(val))
        elif tag == 0x03:
            out.extend(_der_ints(val[1:]))
        elif tag == 0x04:
            t2, v2, _ = _der_read(val, 0)
            if t2 == 0x30:
                out.extend(_der_ints(v2))
    return out

class _RSAKey:
    def __init__(self, n, e, d=None):
        self.n = n; self.e = e; self.d = d
    def size_in_bytes(self):
        return (self.n.bit_length() + 7) // 8

class _RSAShim:
    @staticmethod
    def import_key(data, passphrase=None):
        if isinstance(data, str):
            if '-----' in data:
                import base64 as _b64
                body = ''.join(l.strip() for l in data.splitlines() if l.strip() and not l.startswith('-----'))
                data = _b64.b64decode(body)
            else:
                data = data.encode()
        tag, seq, _ = _der_read(data, 0)
        ints = _der_ints(seq)
        # SPKI: [n, e]; PKCS1 public: [n, e]; PKCS1 private: [0, n, e, d, ...]
        if len(ints) >= 5 and ints[0] == 0 and ints[1] == 0:
            return _RSAKey(ints[2], ints[3], ints[4])
        if len(ints) >= 4 and ints[0] == 0:
            return _RSAKey(ints[1], ints[2], ints[3])
        return _RSAKey(ints[0], ints[1])

class _PKCS1Shim:
    @staticmethod
    def new(key):
        class C:
            def encrypt(self, msg):
                k = key.size_in_bytes()
                ps_len = k - len(msg) - 3
                ps = bytearray()
                while len(ps) < ps_len:
                    b = _os.urandom(ps_len - len(ps))
                    ps.extend(x for x in b if x != 0)
                em = b'\x00\x02' + bytes(ps[:ps_len]) + b'\x00' + msg
                return pow(int.from_bytes(em, 'big'), key.e, key.n).to_bytes(k, 'big')
            def decrypt(self, ct, sentinel=None):
                k = key.size_in_bytes()
                em = pow(int.from_bytes(ct, 'big'), key.d, key.n).to_bytes(k, 'big')
                if em[:2] != b'\x00\x02':
                    return sentinel
                idx = em.find(b'\x00', 2)
                if idx < 0:
                    return sentinel
                return em[idx+1:]
        return C()
# ---- end Crypto fallback ----
try:
    from Crypto.Hash import MD5
except Exception:
    MD5 = _MD5Shim
sys.path.append("..")
try:
    from Crypto.Cipher import AES
except Exception:
    AES = _AESShim
try:
    from Crypto.Util.Padding import pad, unpad
except Exception:
    pad = _pad; unpad = _unpad
from urllib.parse import quote, urlparse
from base64 import b64encode, b64decode
import json
import time
from base.spider import Spider


class Spider(Spider):

    def init(self, extend=""):
        try:
            self.host = self.gethost() or ''
        except Exception:
            self.host = ''
        pass

    def isVideoFormat(self, url):
        pass

    def manualVideoCheck(self):
        pass

    def action(self, action):
        pass

    def destroy(self):
        pass

    def homeContent(self, filter):
        data = self.getdata("/api.php/getappapi.index/initV119")
        dy = {"class": "类型", "area": "地区", "lang": "语言", "year": "年份", "letter": "字母", "by": "排序",
              "sort": "排序"}
        filters = {}
        classes = []
        json_data = data["type_list"]
        homedata = data["banner_list"][8:]
        for item in json_data:
            if item["type_name"] == "全部":
                continue
            has_non_empty_field = False
            jsontype_extend = json.loads(item["type_extend"])
            homedata.extend(item["recommend_list"])
            jsontype_extend["sort"] = "最新,最热,最赞"
            classes.append({"type_name": item["type_name"], "type_id": item["type_id"]})
            for key in dy:
                if key in jsontype_extend and jsontype_extend[key].strip() != "":
                    has_non_empty_field = True
                    break
            if has_non_empty_field:
                filters[str(item["type_id"])] = []
                for dkey in jsontype_extend:
                    if dkey in dy and jsontype_extend[dkey].strip() != "":
                        values = jsontype_extend[dkey].split(",")
                        value_array = [{"n": value.strip(), "v": value.strip()} for value in values if
                                       value.strip() != ""]
                        filters[str(item["type_id"])].append({"key": dkey, "name": dy[dkey], "value": value_array})
        result = {}
        result["class"] = classes
        result["filters"] = filters
        result["list"] = homedata[1:]
        return result

    def homeVideoContent(self):
        pass

    def categoryContent(self, tid, pg, filter, extend):
        body = {"area": extend.get('area', '全部'), "year": extend.get('year', '全部'), "type_id": tid, "page": pg,
                "sort": extend.get('sort', '最新'), "lang": extend.get('lang', '全部'),
                "class": extend.get('class', '全部')}
        result = {}
        data = self.getdata("/api.php/getappapi.index/typeFilterVodList", body)
        result["list"] = data["recommend_list"]
        result["page"] = pg
        result["pagecount"] = 9999
        result["limit"] = 90
        result["total"] = 999999
        return result

    def detailContent(self, ids):
        body = f"vod_id={ids[0]}"
        data = self.getdata("/api.php/getappapi.index/vodDetail", body)
        vod = data["vod"]
        play = []
        names = []
        for itt in data["vod_play_list"]:
            a = []
            names.append(itt["player_info"]["show"])
            for it in itt['urls']:
                it['user_agent'] = itt["player_info"].get("user_agent")
                it["parse"] = itt["player_info"].get("parse")
                a.append(f"{it['name']}${self.e64(json.dumps(it))}")
            play.append("#".join(a))
        vod["vod_play_from"] = "$$$".join(names)
        vod["vod_play_url"] = "$$$".join(play)
        result = {"list": [vod]}
        return result

    def searchContent(self, key, quick, pg="1"):
        body = f"keywords={key}&type_id=0&page={pg}"
        data = self.getdata("/api.php/getappapi.index/searchList", body)
        result = {"list": data["search_list"], "page": pg}
        return result

    def playerContent(self, flag, id, vipFlags):
        ids = json.loads(self.d64(id))
        h = {"User-Agent": (ids['user_agent'] or "okhttp/3.14.9")}
        try:
            if re.search(r'url=', ids['parse_api_url']):
                data = self.fetch(ids['parse_api_url'], headers=h, timeout=10).json()
                url = data.get('url') or data['data'].get('url')
            else:
                body = f"parse_api={ids.get('parse') or ids['parse_api_url'].replace(ids['url'], '')}&url={quote(self.aes(ids['url'], True))}&token={ids.get('token')}"
                b = self.getdata("/api.php/getappapi.index/vodParse", body)['json']
                url = json.loads(b)['url']
                if 'error' in url: raise ValueError(f"解析失败: {url}")
            p = 0
        except Exception as e:
            print('错误信息：', e)
            url, p = ids['url'], 1

        if re.search(r'\.jpg|\.png|\.jpeg', url):
            url = self.Mproxy(url)
        result = {}
        result["parse"] = p
        result["url"] = url
        result["header"] = h
        return result

    def localProxy(self, param):
        return self.Mlocal(param)

    def gethost(self):
        headers = {
            'User-Agent': 'okhttp/3.14.9'
        }
        response = self.fetch('https://ydysdynamicdomainname.68.gy:10678/c9m2js298x82h6/l9m8bx23j2o2p9q/dynamicdomainname.txt',
                              headers=headers).text
        return self.host_late(response.split('\n'))

    def host_late(self, url_list):
        if isinstance(url_list, str):
            urls = [u.strip() for u in url_list.split(',')]
        else:
            urls = url_list

        if len(urls) <= 1:
            return urls[0] if urls else ''

        results = {}
        threads = []

        def test_host(url):
            try:
                start_time = time.time()
                response = requests.head(url,timeout=1.0, allow_redirects=False)
                delay = (time.time() - start_time) * 1000
                results[url] = delay
            except Exception as e:
                results[url] = float('inf')

        for url in urls:
            t = threading.Thread(target=test_host, args=(url,))
            threads.append(t)
            t.start()

        for t in threads:
            t.join()

        return min(results.items(), key=lambda x: x[1])[0]

    def aes(self, text, b=None):
        key = b"k9o3p2c8b7m3z0o8"
        cipher = AES.new(key, AES.MODE_CBC, key)
        if b:
            ct_bytes = cipher.encrypt(pad(text.encode("utf-8"), AES.block_size))
            ct = b64encode(ct_bytes).decode("utf-8")
            return ct
        else:
            pt = unpad(cipher.decrypt(b64decode(text)), AES.block_size)
            return pt.decode("utf-8")

    def header(self):
        t = str(int(time.time()))
        header = {"Referer": self.host,
                  "User-Agent": "okhttp/3.14.9", "app-version-code": "140", "app-ui-mode": "light",
                  "app-api-verify-time": t, "app-user-device-id": self.md5(t),
                  "app-api-verify-sign": self.aes(t, True),
                  "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8"}
        return header

    def getdata(self, path, data=None):
        vdata = self.post(f"{self.host}{path}", headers=self.header(), data=data, timeout=10).json()['data']
        data1 = self.aes(vdata)
        return json.loads(data1)

    def Mproxy(self, url):
        return f"{self.getProxyUrl()}&url={self.e64(url)}&type=m3u8"

    def Mlocal(self, param, header=None):
        url = self.d64(param["url"])
        ydata = self.fetch(url, headers=header, allow_redirects=False)
        data = ydata.content.decode('utf-8')
        if ydata.headers.get('Location'):
            url = ydata.headers['Location']
            data = self.fetch(url, headers=header).content.decode('utf-8')
        parsed_url = urlparse(url)
        durl = parsed_url.scheme + "://" + parsed_url.netloc
        lines = data.strip().split('\n')
        for index, string in enumerate(lines):
            if '#EXT' not in string and 'http' not in string:
                last_slash_index = string.rfind('/')
                lpath = string[:last_slash_index + 1]
                lines[index] = durl + ('' if lpath.startswith('/') else '/') + lpath
        data = '\n'.join(lines)
        return [200, "application/vnd.apple.mpegur", data]

    def e64(self, text):
        try:
            text_bytes = text.encode('utf-8')
            encoded_bytes = b64encode(text_bytes)
            return encoded_bytes.decode('utf-8')
        except Exception as e:
            print(f"Base64编码错误: {str(e)}")
            return ""

    def d64(self, encoded_text):
        try:
            encoded_bytes = encoded_text.encode('utf-8')
            decoded_bytes = b64decode(encoded_bytes)
            return decoded_bytes.decode('utf-8')
        except Exception as e:
            print(f"Base64解码错误: {str(e)}")
            return ""

    def md5(self, text):
        h = MD5.new()
        h.update(text.encode('utf-8'))
        return h.hexdigest()
