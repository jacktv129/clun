# -*- coding: utf-8 -*-
import re
import sys
import json
import time
import struct
import zlib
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
try:
    import urllib3
    urllib3.disable_warnings()
except Exception:
    pass
sys.path.append('..')
from base.spider import Spider
class Spider(Spider):
    def getName(self): return "片库4K"
    def init(self, extend=""):
        self.host = "https://4k01.pianku.online"
        self.headers = {"User-Agent": "Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 Chrome/120.0 Mobile Safari/537.36", "Referer": self.host + "/"}
        self.categories = [{"type_id": "20", "type_name": "电影"}, {"type_id": "37", "type_name": "剧集"}, {"type_id": "43", "type_name": "动漫"}, {"type_id": "45", "type_name": "综艺"}, {"type_id": "47", "type_name": "B站"}, {"type_id": "21", "type_name": "动作片"}, {"type_id": "22", "type_name": "喜剧片"}, {"type_id": "23", "type_name": "爱情片"}]
        try:
            import requests as _rq
            self._sess = _rq.Session()
            self._sess.headers.update(self.headers)
            self._sess.verify = False
        except Exception:
            self._sess = None
        self._search_ok = 0
        self._plines = []
        self._plines_ts = 0
    def _pline_fallback(self):
        return [("自营", "https://svip.qlplayer.cyou/?url="), ("闪电", "https://bfq.txnp.cn/excessive?url="), ("七哥", "https://jx.nnxv.cn/tv.php?url="), ("极速", "https://jx.2s0.cn/player/?url="), ("七七", "https://jx.77flv.cc/?url="), ("Super", "https://super.playr.top/?url="), ("盘古", "https://www.pangujiexi.com/jiexi/?url="), ("冰豆", "https://bd.jx.cn/?url=")]
    def _parse_lines(self):
        if self._plines and time.time() - self._plines_ts < 3600: return self._plines
        try:
            h = self._get(self.host + "/player/?url=https://v.qq.com/x/cover/mzc002008kq4b47/f4102rcpbqv.html")
            m = re.findall(r'data-prefix="([^"]+)"\s+data-name="([^"]+)"', h or "")
            if m:
                self._plines = [(n.strip(), p) for p, n in m if n.strip() and p]
                self._plines_ts = time.time()
                return self._plines
        except Exception:
            pass
        return self._pline_fallback()
    def _outer(self, vodplay_url):
        try:
            h = self._get(vodplay_url)
            if not h: return ""
            m = re.search(r'var\s+player_aaaa\s*=\s*(\{.*?\})', h)
            if not m: return ""
            return (json.loads(m.group(1)).get("url", "") or "").replace("\\/", "/")
        except Exception:
            return ""
    def _req(self, method, url, data=None):
        try:
            if self._sess is not None:
                r = self._sess.request(method, url, data=data, timeout=15, verify=False)
            else:
                r = self.fetch(url, headers=self.headers, timeout=15, verify=False) if method == "GET" else self.post(url, data=data, headers=self.headers, timeout=15, verify=False)
            r.encoding = "utf-8"
            return r
        except Exception:
            return None
    def _get(self, url):
        r = self._req("GET", url)
        return r.text if r is not None and getattr(r, "status_code", 200) == 200 else None
    def _fix(self, u):
        if not u: return ""
        if u.startswith("//"): return "https:" + u
        if u.startswith("/"): return self.host + u
        return u
    def _html(self, content):
        if not content: return None
        return etree.HTML(content.encode("utf-8"))
    def _cards(self, html):
        if not html: return []
        tree = self._html(html)
        if tree is None: return []
        out, seen = [], set()
        for a in tree.xpath('//div[contains(@class,"vod-item")]//a[contains(@href,"/voddetail/")]'):
            try:
                m = re.search(r"/voddetail/(\d+)\.html", a.get("href", ""))
                if not m or m.group(1) in seen: continue
                seen.add(m.group(1))
                name = (a.get("title", "") or "".join(a.xpath('.//h4[contains(@class,"title")]//text()'))).strip()
                if not name: continue
                img = a.xpath('.//img')
                pic = self._fix(img[0].get("src", "") if img else "")
                rem = "".join(a.xpath('.//span[contains(@class,"remarks")]//text()')).strip()
                sub = "".join(a.xpath('.//p[contains(@class,"subtitle")]//text()')).strip()
                out.append({"vod_id": m.group(1), "vod_name": name, "vod_pic": pic, "vod_remarks": rem or sub})
            except Exception:
                continue
        return out
    def _png_x(self, data):
        j = data.find(b"\x89PNG")
        if j > 0: data = data[j:]
        elif j < 0: return None
        pos, pal, idat, w, h, ctype, bitd = 8, None, b"", 0, 0, 0, 0
        while pos + 8 <= len(data):
            ln = struct.unpack(">I", data[pos:pos + 4])[0]
            typ = data[pos + 4:pos + 8]
            chunk = data[pos + 8:pos + 8 + ln]
            if typ == b"IHDR": w, h, bitd, ctype, _, _, _ = struct.unpack(">IIBBBBB", chunk)
            elif typ == b"PLTE": pal = chunk
            elif typ == b"IDAT": idat += chunk
            elif typ == b"IEND": break
            pos += 12 + ln
        if not pal or not idat or w != 240 or h != 450: return None
        raw = zlib.decompress(idat)
        ch = 1
        stride = w * ch
        rows, prev = [], bytearray(stride)
        p = 0
        for _ in range(h):
            f = raw[p]; p += 1
            line = bytearray(raw[p:p + stride]); p += stride
            if f == 1:
                for i in range(ch, stride): line[i] = (line[i] + line[i - ch]) & 255
            elif f == 2:
                for i in range(stride): line[i] = (line[i] + prev[i]) & 255
            elif f == 3:
                for i in range(stride):
                    a = line[i - ch] if i >= ch else 0
                    line[i] = (line[i] + ((a + prev[i]) >> 1)) & 255
            elif f == 4:
                for i in range(stride):
                    a = line[i - ch] if i >= ch else 0
                    b = prev[i]
                    c = prev[i - ch] if i >= ch else 0
                    pp = a + b - c
                    pa, pb, pc = abs(pp - a), abs(pp - b), abs(pp - c)
                    pr = a if pa <= pb and pa <= pc else (b if pb <= pc else c)
                    line[i] = (line[i] + pr) & 255
            elif f != 0: return None
            rows.append(line); prev = line
        lum = [(pal[i] * 299 + pal[i + 1] * 587 + pal[i + 2] * 114) // 1000 for i in range(0, len(pal), 3)]
        th = h // 3
        col = [0] * w
        for x in range(w):
            s = 0
            for y in range(th): s += abs(lum[rows[y][x]] - lum[rows[y + 2 * th][x]])
            col[x] = s
        best, bs, W = 0, -1, 50
        for i in range(w - W + 1):
            s = sum(col[i:i + W])
            if s > bs: bs, best = s, i
        return best
    def _search_pass(self):
        if time.time() < self._search_ok - 30: return True
        for _ in range(10):
            try:
                r = self._req("GET", self.host + "/SlideCaptcha.php?action=get&t=" + str(time.time()))
                if r is None or b"\x89PNG" not in r.content[:60]: continue
                x = self._png_x(r.content)
                if x is None: continue
                c = self._req("GET", self.host + "/SlideCaptcha.php?action=check&x=%d&t=%f" % (x, time.time()))
                if c is None or c.text.strip() != "ok": continue
                v = self._req("POST", self.host + "/verify/search_complete.html", data={"source": "search"})
                d = json.loads(v.text) if v is not None else {}
                if str(d.get("code", "")) == "1":
                    self._search_ok = time.time() + int(d.get("expires", 300))
                    return True
            except Exception:
                continue
        return False
    def homeContent(self, filter):
        return {"class": self.categories, "list": self._cards(self._get(self.host + "/")), "filters": {}}
    def homeVideoContent(self):
        return {"list": self._cards(self._get(self.host + "/"))}
    def categoryContent(self, tid, pg, filter, extend):
        pg = int(pg or 1)
        url = self.host + "/vodtype/%s.html" % tid if pg <= 1 else self.host + "/vodtype/%s-%d.html" % (tid, pg)
        html = self._get(url)
        items = self._cards(html)
        pc = pg
        if html:
            m = re.search(r"/vodtype/%s-(\d+)\.html\" title=\"尾页\"" % re.escape(str(tid)), html)
            if m: pc = int(m.group(1))
            elif "下一页" in html: pc = pg + 1
        return {"page": pg, "pagecount": pc, "limit": len(items), "total": len(items), "list": items}
    def detailContent(self, ids):
        result = {"list": []}
        for vid in ids:
            try:
                html = self._get(self.host + "/voddetail/%s.html" % vid)
                if not html: continue
                tree = self._html(html)
                if tree is None: continue
                name = "".join(tree.xpath('//h1[contains(@class,"detail-title")]/text()')).strip() or "".join(tree.xpath('//h1[contains(@class,"detail-title")]//text()')).strip()
                if not name: continue
                rem = "".join(tree.xpath('//h1[contains(@class,"detail-title")]//span[contains(@class,"detail-remarks")]//text()')).strip()
                img = tree.xpath('//div[contains(@class,"detail-poster")]//img')
                pic = self._fix(img[0].get("src", "") if img else "")
                meta = ["".join(tree.xpath('//div[contains(@class,"detail-meta")][1]//text()')).strip(), "".join(tree.xpath('//div[contains(@class,"detail-meta")][2]//text()')).strip(), "".join(tree.xpath('//div[contains(@class,"detail-meta")][3]//text()')).strip()]
                area = (re.search(r"地区：([^\s]+)", meta[0]).group(1) if re.search(r"地区：([^\s]+)", meta[0]) else "") if len(meta) > 0 else ""
                year = (re.search(r"年份：(\d+)", meta[0]).group(1) if re.search(r"年份：(\d+)", meta[0]) else "") if len(meta) > 0 else ""
                director = meta[1].replace("导演：", "").strip() if len(meta) > 1 else ""
                actor = meta[2].replace("主演：", "").strip() if len(meta) > 2 else ""
                desc = "".join(tree.xpath('//div[contains(@class,"detail-desc")]//p//text()')).strip()
                first = (tree.xpath('//a[contains(@class,"btn-play")]/@href') or tree.xpath('//a[contains(@href,"/vodplay/")]/@href') or [""])[0]
                sources, episodes = [], []
                ph = self._get(self._fix(first)) if first else None
                pt = self._html(ph) if ph else None
                for t in ([pt] if pt is not None else []) + [tree]:
                    mp = {}
                    for s in t.xpath('//span[contains(@class,"source-tab-item")]'):
                        n = "".join(s.xpath(".//text()")).strip()
                        tg = (s.get("data-target") or "").strip()
                        if n and tg: mp[tg] = n
                    for pane in t.xpath('//div[contains(@class,"source-pane")]'):
                        eps = []
                        for a in pane.xpath('.//a[contains(@href,"/vodplay/")]'):
                            n = (a.get("title", "") or "".join(a.xpath(".//text()"))).strip() or "正片"
                            eps.append("%s$%s" % (n, self._fix(a.get("href", ""))))
                        if eps:
                            grp = mp.get(pane.get("id", ""), "线路%d" % (len(sources) + 1))
                            for k, v in [(grp, "#".join(eps))]:
                                if v and (not episodes or episodes[-1] != v or sources[-1] != k):
                                    sources.append(k)
                                    episodes.append(v)
                    if sources: break
                if not sources and first:
                    sources, episodes = ["正片"], ["正片$%s" % self._fix(first)]
                if not sources: continue
                plines = self._parse_lines()
                canon = max(episodes, key=lambda e: len(e.split("#"))) if episodes else ""
                eps = canon.split("#") if canon else []
                first_ep_url = eps[0].split("$", 1)[1] if eps and "$" in eps[0] else self._fix(first)
                outer = self._outer(first_ep_url)
                if plines and outer.startswith("http") and not re.search(r"\.(m3u8|mp4|flv|mkv|webm)(\?|$)", outer):
                    pfrom = "$$$".join(n for n, _ in plines)
                    purl = "$$$".join(canon for _, _ in plines)
                    result["list"].append({"vod_id": vid, "vod_name": name, "vod_pic": pic, "vod_remarks": rem, "vod_area": area, "vod_year": year, "vod_director": director, "vod_actor": actor, "vod_content": desc, "vod_play_from": pfrom, "vod_play_url": purl})
                    continue
                result["list"].append({"vod_id": vid, "vod_name": name, "vod_pic": pic, "vod_remarks": rem, "vod_area": area, "vod_year": year, "vod_director": director, "vod_actor": actor, "vod_content": desc, "vod_play_from": "$$$".join(sources), "vod_play_url": "$$$".join(episodes)})
            except Exception:
                continue
        return result
    def _searchContent_raw(self, key, quick, pg="1"):
        if not self._search_pass(): return {"list": [], "page": int(pg or 1)}
        html = self._get(self.host + "/vodsearch/%s-------------.html" % quote(key))
        return {"list": self._cards(html), "page": int(pg or 1)}
    def playerContent(self, flag, id, vipFlags):
        url = self._fix(id)
        plines = {n: p for n, p in self._parse_lines()}
        if flag in plines and url.startswith("http") and "4k01.pianku.online/vodplay/" in url:
            outer = self._outer(url)
            if outer.startswith("http") and not re.search(r"\.(m3u8|mp4|flv|mkv|webm)(\?|$)", outer):
                from urllib.parse import quote as _q, unquote as _uq
                raw = _uq(url)
                if "/player/?url=" in raw:
                    outer = _uq(raw.split("/player/?url=", 1)[1].split("&")[0])
                return {"parse": 1, "jx": 1, "url": plines[flag] + _q(outer, safe=""), "header": json.dumps(self.headers)}
        if "/player/?url=" in url or any(k in url for k in ("qlplayer.cyou", "txnp.cn", "nnxv.cn", "2s0.cn", "77flv.cc", "playr.top", "pangujiexi", "jx.cn")):
            return {"parse": 1, "jx": 1, "url": url, "header": json.dumps(self.headers)}
        html = self._get(url)
        if html:
            m = re.search(r'var\s+player_aaaa\s*=\s*(\{.*?\})', html)
            if m:
                try:
                    d = json.loads(m.group(1))
                    u = (d.get("url", "") or "").replace("\\/", "/")
                    if u.startswith("http"):
                        if re.search(r"\.(m3u8|mp4|flv|mkv|webm)(\?|$)", u): return {"parse": 0, "url": u, "header": json.dumps(self.headers)}
                        return {"parse": 1, "url": u, "header": json.dumps(self.headers)}
                except Exception:
                    pass
            m = re.search(r'(https?://[^\s"\']+\.m3u8[^\s"\']*)', html)
            if m: return {"parse": 0, "url": m.group(1), "header": json.dumps(self.headers)}
        return {"parse": 1, "url": url, "header": json.dumps(self.headers)}
    def isVideoFormat(self, url): return ".m3u8" in url or ".mp4" in url
    def manualVideoCheck(self): return False
    def localProxy(self, param): return None
    def destroy(self): return None

    def searchContent(self, key, quick, pg="1"):
        data = self._searchContent_raw(key, quick, pg)
        return self._normalize_page(data, pg)

    def _normalize_page(self, data, pg):
        if not isinstance(data, dict):
            data = {"list": data if isinstance(data, list) else []}
        if not isinstance(data.get("list"), list):
            data["list"] = []
        try:
            page = max(1, int(pg))
        except Exception:
            page = 1
        if not data.get("page"):
            data["page"] = page
        if not data.get("limit"):
            data["limit"] = len(data["list"])
        if not data.get("pagecount"):
            data["pagecount"] = page + 1 if data["list"] else page
        return data
