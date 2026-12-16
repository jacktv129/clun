# -*- coding: utf-8 -*-
# by @嗷呜
import json
import sys
import threading
import uuid
import requests
sys.path.append('..')
from base.spider import Spider
import time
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
    from Crypto.Hash import MD5, SHA1
except Exception:
    MD5 = _MD5Shim; SHA1 = _SHA1Shim

class Spider(Spider):
    '''
    配置示例：
    {
        "key": "xxxx",
        "name": "xxxx",
        "type": 3,
        "api": ".所在路径/金牌.py",
        "searchable": 1,
        "quickSearch": 1,
        "filterable": 1,
        "changeable": 1,
        "ext": {
            "site": "https://www.jiabaide.cn,域名2,域名3"
        }
    },
    '''
    def init(self, extend=""):
        if extend:
            hosts=json.loads(extend)['site']
        self.host = self.host_late(hosts)
        pass

    def getName(self):
        pass

    def isVideoFormat(self, url):
        pass

    def manualVideoCheck(self):
        pass

    def destroy(self):
        pass

    def homeContent(self, filter):
        cdata = self.fetch(f"{self.host}/api/mw-movie/anonymous/get/filer/type", headers=self.getheaders()).json()
        fdata = self.fetch(f"{self.host}/api/mw-movie/anonymous/v1/get/filer/list", headers=self.getheaders()).json()
        result = {}
        classes = []
        filters={}
        for k in cdata['data']:
            classes.append({
                'type_name': k['typeName'],
                'type_id': str(k['typeId']),
            })
        sort_values = [{"n": "最近更新", "v": "2"},{"n": "人气高低", "v": "3"}, {"n": "评分高低", "v": "4"}]
        for tid, d in fdata['data'].items():
            current_sort_values = sort_values.copy()
            if tid == '1':
                del current_sort_values[0]
            filters[tid] = [
                {"key": "type", "name": "类型",
                 "value": [{"n": i["itemText"], "v": i["itemValue"]} for i in d["typeList"]]},

                *([] if not d["plotList"] else [{"key": "v_class", "name": "剧情",
                                                 "value": [{"n": i["itemText"], "v": i["itemText"]}
                                                           for i in d["plotList"]]}]),

                {"key": "area", "name": "地区",
                 "value": [{"n": i["itemText"], "v": i["itemText"]} for i in d["districtList"]]},

                {"key": "year", "name": "年份",
                 "value": [{"n": i["itemText"], "v": i["itemText"]} for i in d["yearList"]]},

                {"key": "lang", "name": "语言",
                 "value": [{"n": i["itemText"], "v": i["itemText"]} for i in d["languageList"]]},

                {"key": "sort", "name": "排序", "value": current_sort_values}
            ]
        result['class'] = classes
        result['filters'] = filters
        return result

    def homeVideoContent(self):
        data1 = self.fetch(f"{self.host}/api/mw-movie/anonymous/v1/home/all/list", headers=self.getheaders()).json()
        data2=self.fetch(f"{self.host}/api/mw-movie/anonymous/home/hotSearch",headers=self.getheaders()).json()
        data=[]
        for i in data1['data'].values():
            data.extend(i['list'])
        data.extend(data2['data'])
        vods=self.getvod(data)
        return {'list':vods}

    def categoryContent(self, tid, pg, filter, extend):

        params = {
          "area": extend.get('area', ''),
          "filterStatus": "1",
          "lang": extend.get('lang', ''),
          "pageNum": pg,
          "pageSize": "30",
          "sort": extend.get('sort', '1'),
          "sortBy": "1",
          "type": extend.get('type', ''),
          "type1": tid,
          "v_class": extend.get('v_class', ''),
          "year": extend.get('year', '')
        }
        data = self.fetch(f"{self.host}/api/mw-movie/anonymous/video/list?{self.js(params)}", headers=self.getheaders(params)).json()
        result = {}
        result['list'] = self.getvod(data['data']['list'])
        result['page'] = pg
        result['pagecount'] = 9999
        result['limit'] = 90
        result['total'] = 999999
        return result

    def detailContent(self, ids):
        data=self.fetch(f"{self.host}/api/mw-movie/anonymous/video/detail?id={ids[0]}",headers=self.getheaders({'id':ids[0]})).json()
        vod=self.getvod([data['data']])[0]
        vod['vod_play_from']='拾光有文才'
        vod['vod_play_url'] = '#'.join(
            f"{i['name'] if len(vod['episodelist']) > 1 else vod['vod_name']}${ids[0]}@@{i['nid']}" for i in
            vod['episodelist'])
        vod.pop('episodelist', None)
        return {'list':[vod]}

    def searchContent(self, key, quick, pg="1"):
        params = {
          "keyword": key,
          "pageNum": pg,
          "pageSize": "8",
          "sourceCode": "1"
        }
        data=self.fetch(f"{self.host}/api/mw-movie/anonymous/video/searchByWord?{self.js(params)}",headers=self.getheaders(params)).json()
        vods=self.getvod(data['data']['result']['list'])
        return {'list':vods,'page':pg}

    def playerContent(self, flag, id, vipFlags):
        self.header = {
            'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64; ) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.6478.61 Chrome/126.0.6478.61 Not/A)Brand/8  Safari/537.36',
            'sec-ch-ua-platform': '"Windows"',
            'DNT': '1',
            'sec-ch-ua': '"Not/A)Brand";v="8", "Chromium";v="126", "Google Chrome";v="126"',
            'sec-ch-ua-mobile': '?0',
            'Origin': self.host,
            'Referer': f'{self.host}/'
        }
        ids=id.split('@@')
        pdata = self.fetch(f"{self.host}/api/mw-movie/anonymous/v2/video/episode/url?clientType=1&id={ids[0]}&nid={ids[1]}",headers=self.getheaders({'clientType':'1','id': ids[0], 'nid': ids[1]})).json()
        vlist=[]
        for i in pdata['data']['list']:vlist.extend([i['resolutionName'],i['url']])
        return {'parse':0,'url':vlist,'header':self.header}

    def localProxy(self, param):
        pass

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
                response = requests.head(url, timeout=1.0, allow_redirects=False)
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

    def md5(self, sign_key):
        md5_hash = MD5.new()
        md5_hash.update(sign_key.encode('utf-8'))
        md5_result = md5_hash.hexdigest()
        return md5_result

    def js(self, param):
        return '&'.join(f"{k}={v}" for k, v in param.items())

    def getheaders(self, param=None):
        if param is None:param = {}
        t=str(int(time.time()*1000))
        param['key']='cb808529bae6b6be45ecfab29a4889bc'
        param['t']=t
        sha1_hash = SHA1.new()
        sha1_hash.update(self.md5(self.js(param)).encode('utf-8'))
        sign = sha1_hash.hexdigest()
        deviceid = str(uuid.uuid4())
        headers = {
            'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64; ) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.6478.61 Chrome/126.0.6478.61 Not/A)Brand/8  Safari/537.36',
            'Accept': 'application/json, text/plain, */*',
            'sign': sign,
            't': t,
            'deviceid':deviceid
        }
        return headers

    def convert_field_name(self, field):
        field = field.lower()
        if field.startswith('vod') and len(field) > 3:
            field = field.replace('vod', 'vod_')
        if field.startswith('type') and len(field) > 4:
            field = field.replace('type', 'type_')
        return field

    def getvod(self, array):
        return [{self.convert_field_name(k): v for k, v in item.items()} for item in array]

