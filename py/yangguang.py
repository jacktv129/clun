# -*- coding: utf-8 -*-
"""
TVBox / Hipy / T4 / DrPy Python 爬虫源
站点: 阳光影视  https://www.yangguangbd.com/
"""

import json
import re
import sys
import urllib.error
import urllib.request
from urllib.parse import quote

# ---- pure-python HTML DOM fallback (lxml/bs4/pyquery subset) ----
import re as _re
from html.parser import HTMLParser as _HTMLParser

_VOID = {'area','base','br','col','embed','hr','img','input','link','meta','param','source','track','wbr'}
_AUTOCLOSE = {'li':{'li'},'p':{'p'},'tr':{'tr'},'td':{'td','th'},'th':{'td','th'},
              'option':{'option'},'dt':{'dt','dd'},'dd':{'dt','dd'}}

class _El:
    __slots__ = ('tag','attrib','children','text','tail','parent')
    def __init__(self, tag, attrib=None, parent=None):
        self.tag = tag; self.attrib = attrib or {}; self.children = []
        self.text = None; self.tail = None; self.parent = parent
    def get(self, k, d=None):
        return self.attrib.get(k, d)
    def text_content(self):
        return ''.join(self.itertext())
    def getparent(self):
        return self.parent
    def getnext(self):
        if self.parent is None:
            return None
        sibs = self.parent.children
        i = sibs.index(self)
        return sibs[i+1] if i + 1 < len(sibs) else None
    def getprevious(self):
        if self.parent is None:
            return None
        sibs = self.parent.children
        i = sibs.index(self)
        return sibs[i-1] if i > 0 else None
    def __getitem__(self, i):
        if isinstance(i, str):
            return self.attrib[i]
        return self.children[i]
    def __len__(self):
        return len(self.children)
    def __iter__(self):
        return iter(self.children)
    def itertext(self):
        if self.text:
            yield self.text
        for c in self.children:
            yield from c.itertext()
            if c.tail:
                yield c.tail
    def _desc(self):
        for c in self.children:
            yield c
            yield from c._desc()
    def _root(self):
        n = self
        while n.parent is not None:
            n = n.parent
        return n
    # ---- xpath subset ----
    def xpath(self, expr):
        expr = expr.strip()
        if expr.startswith('string(') and expr.endswith(')'):
            r = self.xpath(expr[7:-1])
            if not r:
                return ''
            v = r[0]
            return v if isinstance(v, str) else ''.join(v.itertext())
        parts = _split_top(expr, '|')
        if len(parts) > 1:
            out, seen = [], set()
            for p in parts:
                for v in self.xpath(p.strip()):
                    k = id(v)
                    if k not in seen:
                        seen.add(k); out.append(v)
            return out
        steps = _parse_steps(expr)
        cur = [self]
        for axis, test, preds in steps:
            nxt = []
            for node in cur:
                if not isinstance(node, _El):
                    continue
                cands = _axis_nodes(node, axis, test)
                for pred in preds:
                    cands = _apply_pred(cands, pred, axis)
                nxt.extend(cands)
            # dedupe preserve order
            seen, cur = set(), []
            for v in nxt:
                k = id(v) if isinstance(v, _El) else ('s', v, len(cur))
                if k not in seen:
                    seen.add(k); cur.append(v)
        return cur
    def findall(self, path):
        if path.startswith('.//') or path.startswith('./') or path.startswith('//'):
            return [v for v in self.xpath(path) if isinstance(v, _El)]
        return [v for v in self.xpath('./' + path) if isinstance(v, _El)]
    def find(self, path):
        r = self.findall(path)
        return r[0] if r else None
    def cssselect(self, sel):
        return _css_select([self], sel)

def _split_top(s, sep):
    parts, depth, q, buf = [], 0, None, ''
    for ch in s:
        if q:
            buf += ch
            if ch == q:
                q = None
            continue
        if ch in '\'"':
            q = ch; buf += ch; continue
        if ch in '[(':
            depth += 1
        elif ch in '])':
            depth -= 1
        if ch == sep and depth == 0:
            parts.append(buf); buf = ''
        else:
            buf += ch
    parts.append(buf)
    return parts

def _parse_steps(expr):
    steps = []
    i, n = 0, len(expr)
    axis = 'child'
    if expr.startswith('.//'):
        axis = 'descendant'; i = 3
    elif expr.startswith('//'):
        axis = 'descendant-or-self-root'; i = 2
    elif expr.startswith('./'):
        axis = 'child'; i = 2
    elif expr.startswith('/'):
        axis = 'child-root'; i = 1
    elif expr.startswith('.'):
        axis = 'self'; i = 1
        if i < n and expr[i] == '/':
            i += 1
    while i < n:
        # read one step
        depth, q, j = 0, None, i
        while j < n:
            ch = expr[j]
            if q:
                if ch == q:
                    q = None
            elif ch in '\'"':
                q = ch
            elif ch in '[(':
                depth += 1
            elif ch in '])':
                depth -= 1
            elif ch == '/' and depth == 0:
                break
            j += 1
        step = expr[i:j].strip()
        if step:
            steps.append(_parse_step(axis, step))
        # determine next axis
        if expr[j:j+2] == '//':
            axis = 'descendant'; i = j + 2
        elif j < n:
            axis = 'child'; i = j + 1
        else:
            i = j
    return steps

def _parse_step(axis, step):
    preds = []
    m = _re.match(r'^([^\[]+)(\[.*\])?$', step, _re.S)
    test = m.group(1).strip()
    rest = m.group(2) or ''
    while rest.startswith('['):
        depth, q, j = 0, None, 0
        while j < len(rest):
            ch = rest[j]
            if q:
                if ch == q:
                    q = None
            elif ch in '\'"':
                q = ch
            elif ch == '[':
                depth += 1
            elif ch == ']':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        preds.append(rest[1:j].strip())
        rest = rest[j+1:]
    if '::' in test:
        ax, test = test.split('::', 1)
        axis = ax.strip(); test = test.strip()
    if test == '..':
        axis, test = 'parent', '*'
    elif test == '.':
        axis, test = 'self', '*'
    return (axis, test, preds)

def _match_test(el, test):
    return test == '*' or el.tag == test.lower()

def _axis_nodes(node, axis, test):
    if test.startswith('@'):
        attr = test[1:]
        if axis in ('child', 'self'):
            return [node.attrib[attr]] if attr in node.attrib else []
        pool = list(node._desc()) if 'descendant' in axis else [node]
        return [e.attrib[attr] for e in pool if attr in e.attrib]
    if test == 'text()':
        if axis == 'child':
            out = []
            if node.text:
                out.append(node.text)
            for c in node.children:
                if c.tail:
                    out.append(c.tail)
            return out
        if axis in ('descendant', 'descendant-or-self-root', 'descendant-or-self'):
            base = node._root() if axis == 'descendant-or-self-root' else node
            return list(base.itertext())
        if axis == 'self':
            return [node.text] if node.text else []
        return []
    if axis == 'child':
        pool = node.children
    elif axis == 'self':
        pool = [node]
    elif axis == 'parent':
        pool = [node.parent] if node.parent is not None else []
    elif axis == 'ancestor':
        pool = []
        p = node.parent
        while p is not None:
            pool.append(p); p = p.parent
    elif axis == 'following-sibling':
        if node.parent is None:
            pool = []
        else:
            sibs = node.parent.children
            pool = sibs[sibs.index(node)+1:]
    elif axis == 'preceding-sibling':
        if node.parent is None:
            pool = []
        else:
            sibs = node.parent.children
            pool = sibs[:sibs.index(node)][::-1]
    elif axis == 'descendant':
        pool = list(node._desc())
    elif axis == 'descendant-or-self':
        pool = [node] + list(node._desc())
    elif axis == 'descendant-or-self-root':
        r = node._root()
        pool = [r] + list(r._desc())
    elif axis == 'child-root':
        pool = node._root().children
    else:
        pool = list(node._desc())
    return [e for e in pool if isinstance(e, _El) and _match_test(e, test)]

def _apply_pred(cands, pred, axis='child'):
    pred = pred.strip()
    if _re.fullmatch(r'\d+', pred):
        idx = int(pred) - 1
        if axis in ('ancestor', 'following-sibling', 'preceding-sibling', 'parent', 'self'):
            return [cands[idx]] if 0 <= idx < len(cands) else []
        groups, order = {}, []
        for c in cands:
            k = id(c.parent) if isinstance(c, _El) and c.parent is not None else None
            if k not in groups:
                groups[k] = []; order.append(k)
            groups[k].append(c)
        return [groups[k][idx] for k in order if idx < len(groups[k])]
    return [c for i, c in enumerate(cands) if _pred_true(c, pred, i + 1)]

def _pred_true(node, pred, pos):
    # top-level or / and
    for op, fn in ((' or ', any), (' and ', all)):
        parts = _split_word(pred, op)
        if len(parts) > 1:
            return fn(_pred_true(node, p, pos) for p in parts)
    pred = pred.strip()
    if pred.startswith('not(') and pred.endswith(')'):
        return not _pred_true(node, pred[4:-1], pos)
    m = _re.fullmatch(r'position\(\)\s*mod\s*(\d+)\s*=\s*(\d+)', pred)
    if m:
        return pos % int(m.group(1)) == int(m.group(2))
    m = _re.fullmatch(r'position\(\)\s*=\s*(\d+)', pred)
    if m:
        return pos == int(m.group(1))
    m = _re.fullmatch(r'(contains|starts-with)\(\s*@([\w-]+)\s*,\s*([\'"])(.*?)\3\s*\)', pred)
    if m:
        if not isinstance(node, _El):
            return False
        v = node.attrib.get(m.group(2), '')
        return (m.group(4) in v) if m.group(1) == 'contains' else v.startswith(m.group(4))
    m = _re.fullmatch(r'(contains|starts-with)\(\s*text\(\)\s*,\s*([\'"])(.*?)\2\s*\)', pred)
    if m:
        v = node if isinstance(node, str) else ''.join(node.itertext())
        return (m.group(3) in v) if m.group(1) == 'contains' else v.startswith(m.group(3))
    m = _re.fullmatch(r'@([\w-]+)\s*=\s*([\'"])(.*?)\2', pred)
    if m:
        return isinstance(node, _El) and node.attrib.get(m.group(1)) == m.group(3)
    m = _re.fullmatch(r'@([\w-]+)', pred)
    if m:
        return isinstance(node, _El) and m.group(1) in node.attrib
    m = _re.fullmatch(r'(parent|ancestor)::([\w*]+)', pred)
    if m:
        # text nodes are plain strings here; parent info lost -> approximate True
        if not isinstance(node, _El):
            return True
        p = node.parent
        while p is not None:
            if m.group(2) == '*' or p.tag == m.group(2):
                return True
            if m.group(1) == 'parent':
                break
            p = p.parent
        return False
    m = _re.fullmatch(r'text\(\)\s*=\s*([\'"])(.*?)\1', pred)
    if m:
        v = node if isinstance(node, str) else (node.text or '')
        return v.strip() == m.group(2)
    return True  # unknown predicate: keep

def _split_word(s, word):
    parts, depth, q, buf, i = [], 0, None, '', 0
    while i < len(s):
        ch = s[i]
        if q:
            buf += ch
            if ch == q:
                q = None
            i += 1; continue
        if ch in '\'"':
            q = ch; buf += ch; i += 1; continue
        if ch in '[(':
            depth += 1
        elif ch in '])':
            depth -= 1
        if depth == 0 and s.startswith(word, i):
            parts.append(buf); buf = ''; i += len(word); continue
        buf += ch; i += 1
    parts.append(buf)
    return parts

class _Parser(_HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = _El('[document]')
        self.stack = [self.root]
    def _add_text(self, data):
        if not data:
            return
        cur = self.stack[-1]
        if cur.children:
            last = cur.children[-1]
            last.tail = (last.tail or '') + data
        else:
            cur.text = (cur.text or '') + data
    def handle_starttag(self, tag, attrs):
        tag = tag.lower()
        if tag in _AUTOCLOSE:
            while len(self.stack) > 1 and self.stack[-1].tag in _AUTOCLOSE[tag]:
                self.stack.pop()
        el = _El(tag, {k: (v if v is not None else '') for k, v in attrs}, self.stack[-1])
        self.stack[-1].children.append(el)
        if tag not in _VOID:
            self.stack.append(el)
    def handle_startendtag(self, tag, attrs):
        tag = tag.lower()
        el = _El(tag, {k: (v if v is not None else '') for k, v in attrs}, self.stack[-1])
        self.stack[-1].children.append(el)
    def handle_endtag(self, tag):
        tag = tag.lower()
        for i in range(len(self.stack) - 1, 0, -1):
            if self.stack[i].tag == tag:
                del self.stack[i:]
                return
    def handle_data(self, data):
        self._add_text(data)

def _parse_html(content):
    if content is None:
        content = ''
    if isinstance(content, bytes):
        content = content.decode('utf-8', 'ignore')
    p = _Parser()
    try:
        p.feed(str(content))
        p.close()
    except Exception:
        pass
    return p.root

# ---- CSS selector subset ----
def _css_simple(el, simple):
    # tag, .cls, #id, [attr], [attr=v], [attr*=v] combos
    pos = 0
    m = _re.match(r'^(\*|[a-zA-Z][\w-]*)', simple)
    if m:
        if m.group(1) != '*' and el.tag != m.group(1).lower():
            return False
        pos = m.end()
    rest = simple[pos:]
    for tok in _re.findall(r'([.#][\w-]+|\[[^\]]+\])', rest):
        if tok.startswith('.'):
            if tok[1:] not in el.attrib.get('class', '').split():
                return False
        elif tok.startswith('#'):
            if el.attrib.get('id') != tok[1:]:
                return False
        else:
            inner = tok[1:-1].strip()
            m2 = _re.fullmatch(r'([\w-]+)\s*([~|^$*]?=)?\s*(?:([\'"])(.*?)\3|([^\s\'"]+))?', inner)
            if not m2:
                return False
            attr, op = m2.group(1), m2.group(2)
            val = m2.group(4) if m2.group(4) is not None else (m2.group(5) or '')
            cur = el.attrib.get(attr)
            if cur is None:
                return False
            if op == '=' and cur != val:
                return False
            if op == '*=' and val not in cur:
                return False
            if op == '^=' and not cur.startswith(val):
                return False
            if op == '$=' and not cur.endswith(val):
                return False
            if op == '~=' and val not in cur.split():
                return False
    return True

def _css_select(roots, selector):
    out, seen = [], set()
    for group in _split_top(selector, ','):
        group = group.strip()
        if not group:
            continue
        # split combinators
        tokens = _re.findall(r'>|[^\s>]+', group)
        cur = roots
        combinator = 'desc'
        for tok in tokens:
            if tok == '>':
                combinator = 'child'; continue
            nxt = []
            for base in cur:
                pool = base.children if combinator == 'child' else list(base._desc())
                # pyquery/bs4: selector may also match descendants only (not self)
                nxt.extend(e for e in pool if _css_simple(e, tok))
            # dedupe
            seen2, cur = set(), []
            for e in nxt:
                if id(e) not in seen2:
                    seen2.add(id(e)); cur.append(e)
            combinator = 'desc'
        for e in cur:
            if id(e) not in seen:
                seen.add(id(e)); out.append(e)
    return out

# ---- lxml-like ----
class _EtreeShim:
    class XMLSyntaxError(Exception):
        pass
    @staticmethod
    def HTML(content, parser=None):
        return _parse_html(content)
    @staticmethod
    def fromstring(content, parser=None):
        root = _parse_html(content)
        return root.children[0] if root.children else root
    @staticmethod
    def HTMLParser(*a, **kw):
        return None
    @staticmethod
    def tostring(el, encoding=None, **kw):
        s = ''.join(el.itertext())
        return s.encode('utf-8') if encoding else s

class _HtmlShim:
    @staticmethod
    def fromstring(content):
        return _parse_html(content)
    @staticmethod
    def document_fromstring(content):
        return _parse_html(content)

# ---- bs4-like ----
class _BSNode:
    def __init__(self, el):
        self._el = el
    @property
    def name(self):
        return self._el.tag if self._el else None
    @property
    def parent(self):
        p = self._el.parent if self._el else None
        return _BSNode(p) if p is not None and p.tag != '[document]' else None
    @property
    def text(self):
        return self.get_text()
    @property
    def attrs(self):
        return self._el.attrib if self._el else {}
    def get_text(self, separator='', strip=False):
        if not self._el:
            return ''
        parts = list(self._el.itertext())
        if strip:
            parts = [p.strip() for p in parts if p.strip()]
        return separator.join(parts)
    def get(self, k, d=None):
        return self._el.attrib.get(k, d) if self._el else d
    def __getitem__(self, k):
        return self._el.attrib[k]
    def has_attr(self, k):
        return bool(self._el) and k in self._el.attrib
    def _wrap(self, els):
        return [_BSNode(e) for e in els]
    def select(self, sel):
        return self._wrap(_css_select([self._el], sel)) if self._el else []
    def select_one(self, sel):
        r = self.select(sel)
        return r[0] if r else None
    def find_all(self, name=None, attrs=None, class_=None, id=None, **kw):
        if not self._el:
            return []
        out = []
        for e in self._el._desc():
            if name and e.tag != name.lower():
                continue
            if class_ and not all(c in e.attrib.get('class', '').split() for c in class_.split()):
                continue
            if id and e.attrib.get('id') != id:
                continue
            if attrs and any(e.attrib.get(k) != v for k, v in attrs.items()):
                continue
            ok = True
            for k, v in kw.items():
                if e.attrib.get(k.rstrip('_')) != v:
                    ok = False
            if ok:
                out.append(_BSNode(e))
        return out
    def find(self, name=None, attrs=None, class_=None, id=None, **kw):
        r = self.find_all(name, attrs, class_, id, **kw)
        return r[0] if r else None
    def __bool__(self):
        return self._el is not None
    def __repr__(self):
        return '<BSNode %s>' % (self.name,)

def _BeautifulSoup(content, parser=None):
    return _BSNode(_parse_html(content))

# ---- pyquery-like ----
class _PQ:
    def __init__(self, els):
        self._els = els
    def __call__(self, sel):
        out = []
        for e in self._els:
            out.extend(_css_select([e], sel))
        seen, uniq = set(), []
        for e in out:
            if id(e) not in seen:
                seen.add(id(e)); uniq.append(e)
        return _PQ(uniq)
    def items(self):
        for e in self._els:
            yield _PQ([e])
    def __iter__(self):
        return iter(self._els)
    def __len__(self):
        return len(self._els)
    def __bool__(self):
        return bool(self._els)
    def text(self):
        return ' '.join(''.join(e.itertext()).strip() for e in self._els).strip()
    def html(self):
        if not self._els:
            return None
        e = self._els[0]
        return (e.text or '') + ''.join(''.join(c.itertext()) + (c.tail or '') for c in e.children)
    def attr(self, name):
        if not self._els:
            return None
        return self._els[0].attrib.get(name)
    def find(self, sel):
        return self(sel)
    def eq(self, i):
        return _PQ(self._els[i:i+1]) if -len(self._els) <= i < len(self._els) else _PQ([])

def _PyQuery(content=None, *a, **kw):
    if content is None:
        return _PQ([])
    if isinstance(content, _El):
        return _PQ([content])
    if isinstance(content, _PQ):
        return content
    if hasattr(content, 'text') and not isinstance(content, (str, bytes)):
        content = content.text  # requests Response
    return _PQ([_parse_html(content)])
# ---- end fallback ----
try:
    from lxml import etree
except Exception:
    etree = _EtreeShim

sys.path.append('..')
try:
    from base.spider import Spider as BaseSpider
except Exception:
    class BaseSpider(object):
        pass


class Spider(BaseSpider):
    HOST = 'https://www.yangguangbd.com'
    UA = ('Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 '
          '(KHTML, like Gecko) Chrome/124.0.0.0 Mobile Safari/537.36')
    TIMEOUT_MS = 15000
    SEARCH_LIMIT = 50

    CATEGORIES = [
        {'type_id': 'dying', 'type_name': '电影'},
        {'type_id': 'dshiju', 'type_name': '电视剧'},
        {'type_id': 'duanjuquanji', 'type_name': '短剧'},
        {'type_id': 'zying', 'type_name': '综艺'},
        {'type_id': 'dman', 'type_name': '动漫'},
    ]

    TYPE_FILTERS = {
        'dying': [
            ('dzuo', '动作电影'), ('jddying', '经典影视'), ('xjup', '喜剧电影'),
            ('khuanp', '科幻电影'), ('aqingp', '爱情电影'), ('jqingp', '剧情电影'),
            ('kbup', '恐怖电影'), ('zzheng', '战争电影'),
        ],
        'dshiju': [
            ('gchanju', '国产剧'), ('mjup', '欧美剧'), ('hguoj', '韩国剧'),
            ('ribenj', '日本剧'), ('gtaiju', '港台剧'), ('tguoj', '泰国剧'),
            ('jilupian', '记录片'),
        ],
        'duanjuquanji': [('duanju', '短剧'), ('aimanju', 'AI短剧')],
        'zying': [
            ('guoczy', '国产综艺'), ('gangtzy', '港台综艺'),
            ('rihanzy', '日韩综艺'), ('oumeizy', '欧美综艺'),
        ],
        'dman': [
            ('guochandm', '国产动漫'), ('rihandm', '日韩动漫'),
            ('oumeidm', '欧美动漫'), ('dmdianying', '动漫电影'),
        ],
    }

    AREA_FILTERS = [
        '国内', '中国香港', '韩国', '日本', '美国', '日韩', '印度', '欧美',
        '中国台湾', '泰国', '英国', '德国', '法国', '意大利', '西班牙',
        '俄罗斯', '加拿大', '巴西', '墨西哥', '澳大利亚',
    ]

    YEAR_FILTERS = [str(y) for y in range(2027, 1999, -1)]

    SORT_FILTERS = [
        {'n': '最新', 'v': 'time'},
        {'n': '最热', 'v': 'hits'},
        {'n': '评分', 'v': 'score'},
    ]

    def __init__(self):
        try:
            super().__init__()
        except Exception:
            pass
        self.host = self.HOST
        self.headers = {
            'User-Agent': self.UA,
            'Referer': self.host + '/',
            'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
            'Accept-Language': 'zh-CN,zh;q=0.9',
        }
        self._filter_cache = {}

    def getName(self):
        return '阳光影视'

    def init(self, extend=''):
        self.host = self.HOST
        self.headers['Referer'] = self.host + '/'
        self._filter_cache = {}

    def destroy(self):
        # self.net 由宿主管理，不能在爬虫中关闭。
        return None

    def isVideoFormat(self, url):
        if not url:
            return False
        u = str(url).lower()
        return '.m3u8' in u or '.mpd' in u or '.mp4' in u or '.flv' in u

    def manualVideoCheck(self):
        return False

    # ------------------------------------------------------------------ #
    # 网络
    # ------------------------------------------------------------------ #
    def _call_net(self, url, headers=None, timeout=15):
        opts_headers = dict(self.headers)
        if headers:
            opts_headers.update(headers)

        net = getattr(self, 'net', None)
        if net is not None and hasattr(net, 'req'):
            response = net.req(url, {'headers': opts_headers, 'timeout': int(timeout * 1000)})
            if not isinstance(response, dict):
                raise RuntimeError('网络层返回了无效响应')
            if response.get('error'):
                raise RuntimeError('请求失败: %s' % response['error'])
            code = response.get('code')
            if code is None:
                raise RuntimeError('网络层响应缺少状态码')
            try:
                code = int(code)
            except (TypeError, ValueError):
                raise RuntimeError('网络层响应状态码无效: %s' % code)
            if not 200 <= code < 300:
                raise RuntimeError('HTTP %d' % code)
            content = response.get('content')
            if isinstance(content, bytes):
                content = content.decode('utf-8', 'replace')
            if content is None:
                content = ''
            if not isinstance(content, str):
                raise RuntimeError('网络层响应正文无效')
            return content

        legacy_fetch = getattr(self, 'fetch', None)
        if callable(legacy_fetch):
            response = legacy_fetch(url, headers=opts_headers, timeout=timeout)
            code = int(getattr(response, 'status_code', 0) or 0)
            if not 200 <= code < 300:
                raise RuntimeError('HTTP %d' % code)
            text = getattr(response, 'text', '') or ''
            if not isinstance(text, str):
                raise RuntimeError('响应正文无效')
            return text

        request = urllib.request.Request(url, headers=opts_headers, method='GET')
        try:
            with urllib.request.urlopen(request, timeout=timeout) as response:
                code = int(getattr(response, 'status', 200) or 200)
                body = response.read()
        except urllib.error.HTTPError as exc:
            raise RuntimeError('HTTP %d' % int(exc.code)) from exc
        except urllib.error.URLError as exc:
            raise RuntimeError('请求失败: %s' % exc) from exc
        except Exception as exc:
            raise RuntimeError('请求失败: %s' % exc) from exc
        if not 200 <= code < 300:
            raise RuntimeError('HTTP %d' % code)
        return body.decode('utf-8', 'replace')

    def _get(self, url, headers=None, timeout=15):
        text = self._call_net(url, headers=headers, timeout=timeout)
        if not text:
            raise RuntimeError('站点返回空正文: %s' % url)
        if '系统安全验证' in text or '请输入验证码' in text:
            raise RuntimeError('站点要求安全验证: %s' % url)
        return text

    @staticmethod
    def _same_host(url):
        try:
            from urllib.parse import urlparse
            host = (urlparse(url).hostname or '').lower()
            return host == 'www.yangguangbd.com' or host.endswith('.yangguangbd.com')
        except Exception:
            return False

    # ------------------------------------------------------------------ #
    # 通用解析
    # ------------------------------------------------------------------ #
    def _html(self, text):
        if not text:
            return None
        # 页面正文已按 UTF-8 解码；显式指定解析编码，避免夹具或缺少
        # meta charset 的页面被 lxml 按 Latin-1 解析而产生乱码。
        parser = etree.HTMLParser(encoding='utf-8')
        return etree.HTML(text.encode('utf-8'), parser=parser)

    def _abs(self, url):
        if not url:
            return ''
        url = str(url).strip().replace('&', '&')
        if url.startswith('//'):
            return 'https:' + url
        if url.startswith('http://') or url.startswith('https://'):
            return url
        if url.startswith('/'):
            return self.host + url
        return self.host + '/' + url

    @staticmethod
    def _clean_name(name):
        name = re.sub(r'\s+', ' ', str(name or '')).strip()
        # 防止壳端把集名中的分隔符提前拆断。
        name = name.replace('$', '＄').replace('#', '＃')
        return name

    @staticmethod
    def _text(node):
        if node is None:
            return ''
        if isinstance(node, (list, tuple)):
            values = []
            for item in node:
                values.extend(item.xpath('.//text()'))
            return re.sub(r'\s+', ' ', ''.join(values)).strip()
        return re.sub(r'\s+', ' ', ''.join(node.xpath('.//text()'))).strip()

    def _parse_cards(self, anchors):
        out, seen = [], set()
        for a in anchors or []:
            href = a.get('href') or ''
            m = re.search(r'/ygn/(\d+)\.html', href)
            if not m:
                continue
            vid = m.group(1)
            if vid in seen:
                continue
            seen.add(vid)
            name = (a.get('title') or '').strip()
            if not name:
                name = (a.xpath('.//img/@alt') or [''])[0].strip()
            pic = (a.get('data-original') or a.get('data-src') or '').strip()
            if not pic:
                pic = (a.xpath('.//img/@data-original') or a.xpath('.//img/@src') or [''])[0].strip()
            remarks = ''
            holder = a.getparent()
            if holder is not None:
                remarks = self._text(holder.xpath('.//span[contains(@class,"pic-text")]'))
            if not name:
                continue
            out.append({
                'vod_id': vid,
                'vod_name': self._clean_name(name),
                'vod_pic': self._abs(pic),
                'vod_remarks': self._clean_name(remarks),
            })
        return out

    def _player_data(self, text):
        if not text:
            return {}
        m = re.search(r'var\s+player_\w+\s*=\s*', text)
        if not m:
            return {}
        try:
            data, _ = json.JSONDecoder().raw_decode(text[m.end():].lstrip())
        except Exception:
            return {}
        return data if isinstance(data, dict) else {}

    # ------------------------------------------------------------------ #
    # 分类与筛选
    # ------------------------------------------------------------------ #
    def _category_url(self, tid, pg, extend):
        ext = extend if isinstance(extend, dict) else {}
        try:
            page = int(pg or 1)
        except (TypeError, ValueError):
            page = 1
        if page < 1:
            page = 1

        type_id = str(ext.get('type') or '').strip()
        if type_id:
            tid = type_id
        area = str(ext.get('area') or '').strip()
        by = str(ext.get('sort') or '').strip()
        year = str(ext.get('year') or '').strip()

        slots = [''] * 12
        slots[0] = str(tid or '').strip()
        if area:
            slots[1] = quote(area, safe='')
        if by in ('time', 'hits', 'score'):
            slots[2] = by
        slots[8] = str(page)
        if year:
            slots[11] = year
        return '%s/ygx/%s.html' % (self.host, '-'.join(slots))

    def _static_filters(self, tid):
        types = [{'n': '全部', 'v': ''}] + [
            {'n': name, 'v': value} for value, name in self.TYPE_FILTERS.get(tid, [])
        ]
        areas = [{'n': '全部', 'v': ''}] + [
            {'n': name, 'v': name} for name in self.AREA_FILTERS
        ]
        years = [{'n': '全部', 'v': ''}] + [
            {'n': year, 'v': year} for year in self.YEAR_FILTERS
        ]
        return [
            {'key': 'type', 'name': '类型', 'value': types},
            {'key': 'area', 'name': '地区', 'value': areas},
            {'key': 'year', 'name': '年份', 'value': years},
            {'key': 'sort', 'name': '排序', 'value': list(self.SORT_FILTERS)},
        ]

    def _live_filters(self, tid):
        text = self._get(self._category_url(tid, 1, {}))
        tree = self._html(text)
        if tree is None:
            raise RuntimeError('分类页解析失败')
        heads = tree.xpath('//div[contains(@class,"stui-pannel_hd")]')
        if not heads:
            raise RuntimeError('分类页缺少筛选区')
        groups = []
        for ul in heads[0].xpath('./ul[contains(@class,"stui-screen__list")]'):
            label = self._text(ul.xpath('./li[1]'))
            values = []
            for a in ul.xpath('./li/a'):
                name = self._text(a)
                href = a.get('href') or ''
                if not name:
                    continue
                if label == '类型':
                    value = href.split('/ygx/')[-1].split('-')[0].strip()
                else:
                    value = name
                if value:
                    values.append({'n': name, 'v': value})
            if not values:
                continue
            if label == '类型':
                key, name = 'type', '类型'
            elif label == '地区':
                key, name = 'area', '地区'
            elif label == '年份':
                key, name = 'year', '年份'
            else:
                continue
            groups.append({
                'key': key,
                'name': name,
                'value': [{'n': '全部', 'v': ''}] + values,
            })
        if not groups:
            raise RuntimeError('分类页筛选区为空')
        groups.append({'key': 'sort', 'name': '排序', 'value': list(self.SORT_FILTERS)})
        return groups

    def _filters(self):
        result = {}
        for cat in self.CATEGORIES:
            tid = cat['type_id']
            if tid not in self._filter_cache:
                try:
                    self._filter_cache[tid] = self._live_filters(tid)
                except Exception:
                    self._filter_cache[tid] = self._static_filters(tid)
            result[tid] = self._filter_cache[tid]
        return result

    def _home_cards(self, tree):
        if tree is None:
            return []
        boxes = tree.xpath('//ul[contains(@class,"stui-vodlist")][not(contains(@class,"stui-vodlist__text"))]')
        if not boxes:
            return []
        return self._parse_cards(boxes[0].xpath('.//a[contains(@class,"stui-vodlist__thumb")]'))

    def homeContent(self, filter):
        text = self._get(self.host + '/')
        tree = self._html(text)
        if tree is None:
            raise RuntimeError('首页解析失败')
        return {
            'class': [dict(c) for c in self.CATEGORIES],
            'list': self._home_cards(tree),
            'filters': self._filters(),
        }

    def homeVideoContent(self):
        text = self._get(self.host + '/')
        tree = self._html(text)
        return {'list': self._home_cards(tree)}

    def categoryContent(self, tid, pg, filter, extend):
        url = self._category_url(tid, pg, extend)
        text = self._get(url)
        tree = self._html(text)
        if tree is None:
            raise RuntimeError('分类页解析失败')
        # 站点对超出末页的页码可能重定向或回落到有效页；必须确认页面
        # 实际显示的当前页，避免把第 1 页误报为请求页。
        page_markers = tree.xpath(
            '//ul[contains(@class,"stui-page")]//span[contains(@class,"num")]')
        current_page = None
        total_pages = None
        for marker in page_markers:
            m = re.search(r'(\d+)\s*/\s*(\d+)', self._text(marker))
            if m:
                current_page = int(m.group(1))
                total_pages = int(m.group(2))
                break
        try:
            page = int(pg or 1)
        except (TypeError, ValueError):
            page = 1
        if current_page and current_page != page:
            raise RuntimeError('分类页码无效: 请求第%d页，站点返回第%d页' % (page, current_page))
        if total_pages is not None and page > total_pages:
            raise RuntimeError('分类页码越界: 请求第%d页，站点仅有%d页' % (page, total_pages))
        anchors = tree.xpath(
            '//ul[contains(@class,"stui-vodlist")][not(contains(@class,"stui-vodlist__text"))]'
            '//a[contains(@class,"stui-vodlist__thumb")]')
        items = self._parse_cards(anchors)
        pagecount = self._pagecount(tree)
        if pagecount < page:
            pagecount = page
        return {
            'page': page,
            'pagecount': pagecount,
            'limit': len(items),
            'list': items,
        }

    @staticmethod
    def _pagecount(tree):
        if tree is None:
            return 1
        raw = tree.xpath('string(//ul[contains(@class,"stui-page")]//span[contains(@class,"num")])').strip()
        m = re.search(r'(\d+)\s*/\s*(\d+)', raw)
        if m:
            return max(1, int(m.group(2)))
        return 1

    # ------------------------------------------------------------------ #
    # 搜索（站点公开 suggest 接口，避开验证码搜索页）
    # ------------------------------------------------------------------ #
    def searchContent(self, key, quick, pg='1'):
        try:
            page = int(pg or 1)
        except (TypeError, ValueError):
            page = 1
        keyword = str(key or '').strip()
        if not keyword or page < 1:
            return {'page': page, 'pagecount': 1, 'limit': 0, 'list': []}
        if page > 1:
            # 站点 suggest 接口不提供分页参数，第二页及以后明确为空。
            return {'page': page, 'pagecount': 1, 'limit': self.SEARCH_LIMIT, 'list': []}

        url = '%s/index.php/ajax/suggest?mid=1&wd=%s&limit=%d' % (
            self.host, quote(keyword, safe=''), self.SEARCH_LIMIT)
        text = self._get(url, headers={'Accept': 'application/json, text/javascript, */*; q=0.01'})
        try:
            data = json.loads(text)
        except Exception:
            raise RuntimeError('搜索接口返回了非 JSON 正文')
        if not isinstance(data, dict):
            raise RuntimeError('搜索接口返回了无效 JSON')
        if int(data.get('code') or 0) != 1:
            raise RuntimeError('搜索接口返回错误: %s' % data.get('msg'))
        rows = data.get('list') or []
        items, seen = [], set()
        for row in rows:
            if not isinstance(row, dict):
                continue
            vid = str(row.get('id') or '').strip()
            name = self._clean_name(row.get('name') or '')
            if not vid or not name or vid in seen:
                continue
            seen.add(vid)
            items.append({
                'vod_id': vid,
                'vod_name': name,
                'vod_pic': self._abs(row.get('pic') or ''),
                'vod_remarks': '',
            })
        limit = data.get('limit')
        try:
            limit = int(limit)
        except (TypeError, ValueError):
            limit = len(items)
        return {'page': 1, 'pagecount': 1, 'limit': limit, 'list': items}

    # ------------------------------------------------------------------ #
    # 详情与播放线路
    # ------------------------------------------------------------------ #
    def _recommend_cards(self, tree):
        if tree is None:
            return []
        for head in tree.xpath('//div[contains(@class,"stui-pannel_hd")]'):
            title = self._text(head.xpath('.//h2'))
            if title != '猜你喜欢':
                continue
            box = head.getparent()
            panel = box.getparent() if box is not None else None
            if panel is None:
                continue
            return self._parse_cards(panel.xpath('.//a[contains(@class,"stui-vodlist__thumb")]'))
        return []

    def _play_lines(self, tree):
        lines = []
        for box in tree.xpath('//div[contains(@class,"stui-pannel-box")][contains(@class,"playlist")]'):
            name = self._text(box.xpath('.//h2[contains(@class,"title")]'))
            if not name:
                name = '播放线路%d' % (len(lines) + 1)
            episodes = []
            for a in box.xpath('.//ul[contains(@class,"stui-content__playlist")]//a'):
                href = a.get('href') or ''
                if not href:
                    continue
                episodes.append({
                    'name': self._clean_name(self._text(a)),
                    'value': self._abs(href),
                })
            if episodes:
                lines.append({'name': name, 'episodes': episodes})
        return lines

    def _detail_meta(self, tree, player):
        meta = {}
        detail = tree.xpath('//div[contains(@class,"stui-content__detail")]')
        labels = {
            '类型': 'vod_class',
            '地区': 'vod_area',
            '年份': 'vod_year',
            '主演': 'vod_actor',
            '导演': 'vod_director',
            '状态': 'vod_remarks',
        }
        label_pattern = '|'.join(labels)
        boundary = r'\s+(?=(?:%s)\s*[:：])' % label_pattern
        if detail:
            for p in detail[0].xpath('.//p'):
                text = self._text(p)
                if not text:
                    continue
                for m in re.finditer(
                    r'(%s)\s*[:：]\s*(.*?)(?=%s|$)' % (label_pattern, boundary),
                    text,
                ):
                    key = labels[m.group(1)]
                    value = self._clean_name(m.group(2))
                    if value and not meta.get(key):
                        meta[key] = value
        vod_data = player.get('vod_data') if isinstance(player, dict) else None
        if isinstance(vod_data, dict):
            if vod_data.get('vod_actor') and len(str(vod_data.get('vod_actor'))) > len(meta.get('vod_actor', '')):
                meta['vod_actor'] = self._clean_name(vod_data.get('vod_actor'))
            if vod_data.get('vod_director') and len(str(vod_data.get('vod_director'))) > len(meta.get('vod_director', '')):
                meta['vod_director'] = self._clean_name(vod_data.get('vod_director'))
            if vod_data.get('vod_class') and not meta.get('vod_class'):
                meta['vod_class'] = self._clean_name(vod_data.get('vod_class'))
        return meta

    def _detail_content(self, tree):
        if tree is None:
            return ''
        for head in tree.xpath('//div[contains(@class,"stui-pannel_hd")]'):
            if self._text(head.xpath('.//h2')) != '剧情深度解析':
                continue
            box = head.getparent()
            if box is None:
                continue
            parts = []
            for p in box.xpath('.//div[contains(@class,"stui-pannel_bd")]//p'):
                text = self._text(p)
                if text:
                    parts.append(text)
            if parts:
                return '\n'.join(parts)
        return ''

    def _detail(self, vid):
        detail_url = '%s/ygn/%s.html' % (self.host, vid)
        detail_text = self._get(detail_url)
        tree = self._html(detail_text)
        if tree is None:
            raise RuntimeError('详情页解析失败: %s' % vid)

        name = self._text(tree.xpath('//h1'))
        pic = (tree.xpath('//div[contains(@class,"stui-content__thumb")]//img/@data-original') or [''])[0]
        if not pic:
            pic = (tree.xpath('//div[contains(@class,"stui-content__thumb")]//img/@src') or [''])[0]

        play_url = '%s/ygb/%s-1-1.html' % (self.host, vid)
        play_text = self._get(play_url)
        play_tree = self._html(play_text)
        player = self._player_data(play_text)
        lines = self._play_lines(play_tree)
        if not lines:
            href = (tree.xpath('//div[contains(@class,"play-btn")]//a/@href') or [''])[0]
            if href:
                lines = [{
                    'name': '播放线路1',
                    'episodes': [{'name': '播放', 'value': self._abs(href)}],
                }]

        item = {
            'vod_id': vid,
            'vod_name': self._clean_name(name),
            'vod_pic': self._abs(pic),
            'vod_play_from': '$$$'.join(line['name'] for line in lines),
            'vod_play_url': '$$$'.join(
                '#'.join('%s$%s' % (ep['name'], ep['value']) for ep in line['episodes'])
                for line in lines),
        }
        item.update(self._detail_meta(tree, player))
        content = self._detail_content(tree)
        if content:
            item['vod_content'] = content
        return item

    def detailContent(self, ids):
        items = []
        for raw in (ids or []):
            vid = str(raw).strip()
            m = re.search(r'(\d+)', vid)
            if not m:
                continue
            detail_url = '%s/ygn/%s.html' % (self.host, m.group(1))
            if not self._same_host(detail_url):
                raise RuntimeError('详情地址无效: %s' % detail_url)
            items.append(self._detail(m.group(1)))
        return {'list': items}

    # ------------------------------------------------------------------ #
    # 播放
    # ------------------------------------------------------------------ #
    def playerContent(self, flag, id, vipFlags):
        play_id = str(id or '')
        m = re.search(r'/ygb/(\d+)-(\d+)-(\d+)\.html', play_id)
        if not m:
            return {'parse': 0, 'url': '', 'msg': '无效的播放地址'}
        vid, sid, nid = m.group(1), m.group(2), m.group(3)
        page_url = '%s/ygb/%s-%s-%s.html' % (self.host, vid, sid, nid)
        if not self._same_host(page_url):
            raise RuntimeError('播放地址无效: %s' % page_url)
        text = self._get(page_url)
        player = self._player_data(text)
        url = str(player.get('url') or '').strip()
        if player.get('encrypt') not in (0, '0', None) or not url:
            found = re.search(r'https?://[^\s"\'<>]+\.m3u8[^\s"\'<>]*', text)
            url = found.group(0) if found else ''
        if not url:
            return {'parse': 1, 'url': page_url, 'header': dict(self.headers)}
        url = self._abs(url)
        header = {'User-Agent': self.UA, 'Referer': self.host + '/'}
        return {'parse': 0, 'url': url, 'header': header}

    # ------------------------------------------------------------------ #
    # 站内推荐（详情页与播放页都存在“猜你喜欢”）
    # ------------------------------------------------------------------ #
    def recommendContent(self, ids, pg=1):
        try:
            page = int(pg or 1)
        except (TypeError, ValueError):
            page = 1
        if page > 1:
            return {'list': [], 'page': page, 'pagecount': 1}
        items, seen = [], set()
        for raw in (ids or []):
            m = re.search(r'(\d+)', str(raw))
            if not m:
                continue
            vid = m.group(1)
            try:
                detail_tree = self._html(self._get('%s/ygn/%s.html' % (self.host, vid)))
            except Exception:
                detail_tree = None
            # 详情页与播放页的推荐区块相互独立，均需抓取并去重合并。
            for card in self._recommend_cards(detail_tree):
                if card['vod_id'] in seen:
                    continue
                seen.add(card['vod_id'])
                items.append(card)
            try:
                play_tree = self._html(self._get('%s/ygb/%s-1-1.html' % (self.host, vid)))
            except Exception:
                play_tree = None
            # 播放页推荐可能与详情页不同，不能因详情页已有结果而跳过。
            for card in self._recommend_cards(play_tree):
                if card['vod_id'] in seen:
                    continue
                seen.add(card['vod_id'])
                items.append(card)
            if items:
                break
        return {'list': items, 'page': 1, 'pagecount': 1}
