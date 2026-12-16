# -*- coding: utf-8 -*-
import re, json, requests, urllib.parse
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
    from base.spider import Spider as BaseSpider
except ImportError:
    class BaseSpider:
        def init(self, extend=""): pass
        def getName(self): return "剧踪"
        def isVideoFormat(self, url): return False
        def manualVideoCheck(self): return False
        def destroy(self): pass
        def localProxy(self, param): return None
        def homeContent(self, filter): return {"class": [], "list": [], "filters": {}}
        def homeVideoContent(self): return {"list": []}
        def categoryContent(self, tid, pg, filter, extend): return {"list": [], "page": int(pg or 1), "pagecount": 1, "limit": 0, "total": 0}
        def detailContent(self, ids): return {"list": []}
        def searchContent(self, key, quick, pg="1"): return {"list": [], "page": int(pg or 1)}
        def playerContent(self, flag, id, vipFlags): return {"parse": 0, "url": id or "", "header": {}}

HOST = "https://www.juzong01.me"
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
CATS = [
    ("1", "电影"), ("2", "剧集"), ("3", "综艺"), ("4", "动漫"),
    ("6", "动作片"), ("7", "喜剧片"), ("8", "爱情片"), ("9", "科幻片"),
    ("10", "恐怖片"), ("11", "剧情片"), ("12", "战争片"), ("13", "国产剧"),
    ("14", "港台剧"), ("15", "日韩剧"), ("16", "欧美剧"), ("20", "海外剧"),
    ("22", "犯罪片"), ("23", "动画片"),
]


class Spider(BaseSpider):
    name = "剧踪"

    def getName(self):
        return self.name

    def init(self, extend=""):
        ext = {}
        if extend:
            try:
                ext = json.loads(extend) if str(extend).strip().startswith("{") else {}
            except Exception:
                pass
        self.host = (ext.get("host") or HOST).rstrip("/")
        self.timeout = int(ext.get("timeout") or 15)
        self.headers = {
            "User-Agent": UA,
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "zh-CN,zh;q=0.9",
            "Referer": self.host + "/",
        }
        self.session = requests.Session()
        self.session.headers.update(self.headers)
        self._cookie_ok = False

    def _ensure_cookie(self):
        if self._cookie_ok:
            return
        try:
            self.session.get(self.host + "/", timeout=self.timeout, verify=False, allow_redirects=True)
        except Exception:
            pass
        self._cookie_ok = True

    def _get(self, url, timeout=None):
        self._ensure_cookie()
        try:
            r = self.session.get(url, timeout=timeout or self.timeout, verify=False)
            r.encoding = r.apparent_encoding or "utf-8"
            return r.text or ""
        except Exception:
            return ""

    def _post(self, url, data):
        try:
            r = self.session.post(url, data=data, timeout=self.timeout, verify=False)
            r.encoding = r.apparent_encoding or "utf-8"
            return r.text or ""
        except Exception:
            return ""

    def _fix(self, u):
        if not u:
            return ""
        u = u.strip()
        if u.startswith("//"):
            return "https:" + u
        if u.startswith("/"):
            return self.host + u
        return u

    def _parse_list(self, html):
        if not html:
            return []
        tree = etree.HTML(html)
        items, seen = [], set()
        nodes = tree.xpath('//a[contains(@class,"stui-vodlist__thumb") and contains(@href,"/voddetail/")]')
        for a in nodes:
            href = a.get("href", "")
            m = re.search(r"/voddetail/(\d+)", href)
            if not m or m.group(1) in seen:
                continue
            seen.add(m.group(1))
            pic = self._fix(a.get("data-original") or a.get("data-src") or "")
            if not pic:
                img = a.xpath(".//img")
                if img:
                    pic = self._fix(img[0].get("data-original") or img[0].get("src", ""))
            if not pic:
                style = a.get("style", "") or ""
                bm = re.search(r'url\(["\']?([^"\')\s]+)', style)
                if bm:
                    pic = self._fix(bm.group(1))
            title = (a.get("title") or "").strip()
            if not title and img:
                title = img[0].get("alt", "").strip()
            if not title:
                title = "".join(a.xpath('.//text()')).strip()
            if not title:
                continue
            remark = ""
            mr = a.xpath('.//span[contains(@class,"pic-text")]//text()')
            if mr:
                remark = "".join(mr).strip()
            if not remark:
                parent = a.getparent()
                if parent is not None:
                    pr = parent.xpath('.//p[contains(@class,"text")]//text()')
                    if pr:
                        remark = "".join(pr).strip()[:30]
            items.append({
                "vod_id": m.group(1),
                "vod_name": title,
                "vod_pic": pic,
                "vod_remarks": remark,
            })
        return items

    def homeContent(self, filter):
        classes = [{"type_id": c[0], "type_name": c[1]} for c in CATS]
        html = self._get(self.host + "/")
        recs = self._parse_list(html)[:30] if html else []
        return {"class": classes, "list": recs, "filters": {}}

    def homeVideoContent(self):
        html = self._get(self.host + "/")
        return {"list": self._parse_list(html)[:30]}

    def categoryContent(self, tid, pg, filter, extend):
        pg = int(pg or 1)
        url = f"{self.host}/vodshow/{tid}-----------{pg}---.html" if pg > 1 else f"{self.host}/vodshow/{tid}-----------/"
        if pg == 1:
            url = f"{self.host}/vodtype/{tid}/"
        html = self._get(url)
        lst = self._parse_list(html)
        # 从页面提取总页数
        pagecount = pg
        if html:
            tree = etree.HTML(html)
            pages = tree.xpath('//ul[contains(@class,"pagination")]//a/@href')
            nums = []
            for p in pages:
                pm = re.search(r"/vodshow/\d+-----------(\d+)", p)
                if pm:
                    nums.append(int(pm.group(1)))
            if nums:
                pagecount = max(nums)
        return {"list": lst, "page": pg, "pagecount": max(pagecount, pg),
                "limit": len(lst), "total": pagecount * 36 if pagecount > 1 else len(lst)}

    def detailContent(self, ids):
        result = {"list": []}
        vid = ids[0] if isinstance(ids, list) else ids
        vid = str(vid).strip()
        html = self._get(f"{self.host}/voddetail/{vid}/")
        if not html:
            return result
        tree = etree.HTML(html)
        # 标题
        name = "".join(tree.xpath('//h1//text()')).strip()
        if not name:
            name = "".join(tree.xpath('//h2//text()')).strip()
        # 海报
        pic = ""
        img_node = tree.xpath('//div[contains(@class,"stui-content__thumb")]//img')
        if img_node:
            pic = self._fix(img_node[0].get("data-original") or img_node[0].get("src", ""))
        if not pic:
            pic = self._fix("".join(tree.xpath('//meta[@property="og:image"]/@content')))
        # 简介
        desc = ""
        desc_node = tree.xpath('//span[contains(@class,"detail-content")]//text()')
        if desc_node:
            desc = "".join(desc_node).strip()
        if not desc:
            desc = "".join(tree.xpath('//meta[@name="description"]/@content')).strip()
        # 年份
        year = ""
        ym = re.search(r'(\d{4})', "".join(tree.xpath('//p[contains(@class,"data")]//text()')))
        if ym:
            year = ym.group(1)
        # 类型
        area = ""
        type_text = "".join(tree.xpath('//p[contains(@class,"data")]//text()'))
        am = re.search(r'地区[：:]\s*(\S+)', type_text)
        if am:
            area = am.group(1)
        # 主演/导演
        actor = " ".join("".join(a.xpath('.//text()')).strip() for a in tree.xpath('//p[contains(@class,"data")]//a[contains(@href,"vodsearch")]'))
        # 从"主演"和"导演"字段提取
        actors, directors = [], []
        for p in tree.xpath('//p[contains(@class,"data")]'):
            pt = "".join(p.xpath('.//text()')).strip()
            if pt.startswith("主演"):
                actors = [a.strip() for a in "".join(p.xpath('.//a//text()')).split() if a.strip()]
            elif pt.startswith("导演"):
                directors = [a.strip() for a in "".join(p.xpath('.//a//text()')).split() if a.strip()]

        # 播放线路和剧集
        sources, episodes = [], []
        panels = tree.xpath('//div[contains(@class,"stui-pannel") and contains(@class,"playlist")]')
        for panel in panels:
            # 线路名
            src_title = "".join(panel.xpath('.//h3[contains(@class,"title")]//text()')).strip()
            src_title = re.sub(r'[\s]+', ' ', src_title).strip()
            if not src_title:
                src_title = f"线路{len(sources) + 1}"
            # 剧集列表
            eps = panel.xpath('.//ul[contains(@class,"stui-content__playlist")]//a')
            ep_list = []
            for a in eps:
                ep_name = "".join(a.xpath('.//text()')).strip()
                ep_href = a.get("href", "")
                if not ep_name or not ep_href:
                    continue
                ep_list.append(f"{ep_name}${self._fix(ep_href)}")
            if ep_list:
                sources.append(src_title)
                episodes.append("#".join(ep_list))

        if not sources:
            return result

        result["list"].append({
            "vod_id": vid,
            "vod_name": name,
            "vod_pic": pic,
            "vod_year": year,
            "vod_area": area,
            "vod_actor": " ".join(actors),
            "vod_director": " ".join(directors),
            "vod_content": desc,
            "vod_remarks": f"{year}".strip(),
            "vod_play_from": "$$$".join(sources),
            "vod_play_url": "$$$".join(episodes),
        })
        return result

    def _searchContent_raw(self, key, quick, pg="1"):
        pg = int(pg or 1)
        url = f"{self.host}/vodsearch/-------------/?wd={urllib.parse.quote(key)}"
        html = self._get(url)
        return {"list": self._parse_list(html), "page": pg}

    def playerContent(self, flag, id, vipFlags):
        url = (id or "").strip()
        if not url:
            return {"parse": 0, "url": "", "header": {}}
        # 直链直接返回
        if re.search(r"\.(m3u8|mp4|flv|mkv|ts)(\?|$)", url, re.I):
            return {"parse": 0, "url": url, "header": self.headers}
        # 如果是本站播放页，提取 player_data 尝试解密
        if self.host in url and "/vodplay/" in url:
            html = self._get(url)
            if html:
                m = re.search(r'var\s+player_data\s*=\s*(\{.*?\})\s*<', html, re.S)
                if m:
                    try:
                        pd = json.loads(m.group(1))
                        play_url = (pd.get("url") or "").strip()
                        encrypt = str(pd.get("encrypt", "0"))
                        if encrypt == "1":
                            play_url = urllib.parse.unquote(play_url)
                        elif encrypt == "2":
                            play_url = urllib.parse.unquote(
                                __import__("base64").b64decode(play_url).decode("utf-8", "ignore"))
                        if play_url and re.search(r"\.(m3u8|mp4)(\?|$)", play_url, re.I):
                            return {"parse": 0, "url": play_url,
                                    "header": {"User-Agent": UA, "Referer": self.host + "/"}}
                    except Exception:
                        pass
            # 解密失败或非直链，让 TVBox 播放器渲染页面
            return {"parse": 1, "url": url,
                    "header": {"User-Agent": UA, "Referer": self.host + "/"}}
        # 非本站 URL，交由播放器处理
        return {"parse": 1, "url": url, "header": {"User-Agent": UA}}

    def searchContentPage(self, key, quick, page):
        return self.searchContent(key, quick, str(page))

    def isVideoFormat(self, url):
        return bool(re.search(r"\.(m3u8|mp4|flv|mkv|ts)(\?|$)", url or "", re.I))

    def manualVideoCheck(self):
        return False

    def localProxy(self, param):
        return None

    def destroy(self):
        try:
            self.session.close()
        except Exception:
            pass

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
