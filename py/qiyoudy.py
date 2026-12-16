# -*- coding: utf-8 -*-
"""奇优影视（T4 Python）Spider。"""

import html as html_lib
import json
import re
import sys
from urllib.parse import quote, urljoin, urlparse

import requests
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

sys.path.append("..")
from base.spider import Spider


class Spider(Spider):
    """奇优影视 HTML 站。"""

    name = "奇优影院"
    host = "https://www.cbbnb.com"
    timeout = 20
    user_agent = (
        "Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/120.0 Mobile Safari/537.36"
    )
    categories = [
        {"type_id": "1", "type_name": "电影"},
        {"type_id": "2", "type_name": "电视剧"},
        {"type_id": "3", "type_name": "动漫"},
        {"type_id": "4", "type_name": "综艺"},
    ]

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.host = self.host.rstrip("/")
        self.session = requests.Session()
        self._https_hosts = {}
        self.headers = {
            "User-Agent": self.user_agent,
            "Referer": self.host + "/",
        }
        self.session.headers.update(self.headers)

    def init(self, extend=""):
        """初始化会话；extend 可覆盖站点域名。"""
        self.extend = str(extend or "")
        candidate = self.extend.strip().rstrip("/")
        if candidate.startswith(("http://", "https://")):
            self.host = candidate
        self.headers["Referer"] = self.host + "/"
        self.session.headers.update(self.headers)
        self.session.cookies.clear()
        self._https_hosts = {}
        return None

    def getName(self):
        return "奇优影院"

    def getDependence(self):
        return []

    def isVideoFormat(self, url):
        value = str(url or "")
        path = urlparse(value).path
        return bool(re.search(r"\.(?:m3u8|mp4|flv|ts)(?:$|[?#])", path, re.I))

    def manualVideoCheck(self):
        return False

    def homeContent(self, filter):
        html = self._get(self.host + "/index.html")
        return {
            "class": self.categories,
            "list": self._parse_list(html),
            "filters": {},
        }

    def homeVideoContent(self):
        html = self._get(self.host + "/index.html")
        return {"list": self._parse_list(html)}

    def categoryContent(self, tid, pg, filter, extend):
        page = self._page_number(pg)
        url = (
            f"{self.host}/list/{tid}.html"
            if page == 1
            else f"{self.host}/list/{tid}_{page}.html"
        )
        html = self._get(url)
        items = self._parse_list(html)
        pagecount = self._pagecount(html, page)
        return {
            "page": page,
            "pagecount": pagecount,
            "limit": len(items) or 20,
            "total": 0,
            "list": items,
        }

    def detailContent(self, ids):
        videos = []
        for vod_id in self._id_list(ids):
            try:
                html = self._get(f"{self.host}/view/{vod_id}.html")
                if not html:
                    continue
                tree = self._html_tree(html)
                name = self._first_text(tree, "//h1//text()") or vod_id
                pic = self._first_value(
                    tree,
                    '//div[contains(@class,"stui-content__thumb")]//img/@data-original',
                    '//div[contains(@class,"stui-content__thumb")]//img/@data-src',
                    '//div[contains(@class,"stui-content__thumb")]//img/@data-lazy-src',
                    '//div[contains(@class,"stui-content__thumb")]//img/@src',
                    '//meta[@property="og:image"]/@content',
                )
                sources, episodes = self._parse_sources(tree)
                videos.append(
                    {
                        "vod_id": vod_id,
                        "vod_name": name,
                        "vod_pic": self._proxy_picture(self._normalize_picture(pic)),
                        "vod_play_from": "$$$".join(sources),
                        "vod_play_url": "$$$".join(episodes),
                    }
                )
            except Exception as exc:
                self.log({"action": "detail_failed", "vod_id": vod_id, "error": str(exc)})
        return {"list": videos}

    def searchContent(self, key, quick, pg="1"):
        page = self._page_number(pg)
        try:
            response = self.session.post(
                self.host + "/search.php",
                data={"searchword": str(key or "")},
                headers=self.headers,
                timeout=self.timeout,
            )
            self._raise_for_status(response, self.host + "/search.php")
            html = self._decode(response)
            if "正在验证访问" in html and "ccguard" in html:
                match = re.search(r'document\.cookie=["\']ccguard=([^;"\']+)', html)
                if not match:
                    raise ValueError("search access guard failed")
                self.session.cookies.set(
                    "ccguard",
                    match.group(1),
                    domain=urlparse(self.host).hostname,
                    path="/",
                )
                response = self.session.post(
                    self.host + "/search.php",
                    data={"searchword": str(key or "")},
                    headers=self.headers,
                    timeout=self.timeout,
                )
                self._raise_for_status(response, self.host + "/search.php")
                html = self._decode(response)
        except Exception as exc:
            self.log({"action": "search_failed", "keyword": str(key or ""), "error": str(exc)})
            raise
        items = self._parse_list(html)
        return {
            "list": items,
            "page": page,
            "pagecount": 1 if items else 0,  # noqa: E712
            "limit": len(items) or 20,
            "total": len(items),
        }

    def playerContent(self, flag, id, vipFlags):
        play_url = self._resolve_media(self._fix(id))
        if not play_url:
            return {"parse": 0, "url": ""}
        parsed = urlparse(play_url)
        header = {"User-Agent": self.user_agent}
        if parsed.scheme and parsed.netloc:
            header["Referer"] = f"{parsed.scheme}://{parsed.netloc}/"
        return {"parse": 0, "url": play_url, "header": json.dumps(header)}

    def localProxy(self, params):
        """代理远程封面，保留真实图片字节与 MIME。"""
        if isinstance(params, str):
            try:
                params = json.loads(params)
            except Exception:
                params = {}
        if not isinstance(params, dict):
            return [404, "text/plain", b"", {}]
        kind = str(params.get("type") or params.get("action") or params.get("do") or "").lower()
        if kind not in ("img", "image"):
            return [404, "text/plain", b"", {}]
        url = str(params.get("url") or "").strip()
        if not url:
            return [404, "text/plain", b"", {}]
        try:
            from urllib.parse import unquote

            url = unquote(url).replace("\\/", "/")
        except Exception:
            pass
        if url.startswith("//"):
            url = "https:" + url
        if not url.startswith(("http://", "https://")):
            return [404, "text/plain", b"", {}]
        try:
            response = self.session.get(
                url,
                headers={
                    "User-Agent": self.user_agent,
                    "Referer": self.host + "/",
                    "Accept": "image/webp,image/jpeg,image/png,image/*,*/*;q=0.8",
                },
                timeout=self.timeout,
                allow_redirects=True,
            )
            self._raise_for_status(response, url)
            data = response.content or b""
            mime = self._image_mime(data)
            if not mime:
                return [404, "text/plain", b"", {}]
            return [200, mime, data, {"Cache-Control": "public, max-age=3600"}]
        except Exception as exc:
            self.log({"action": "image_proxy_failed", "url": url[:160], "error": str(exc)})
            return [404, "text/plain", b"", {}]

    def liveContent(self, url):
        return ""

    def action(self, action):
        return {}

    def destroy(self):
        try:
            self.session.close()
        except Exception:
            pass
        return None

    def _get(self, url, referer=None):
        headers = dict(self.headers)
        if referer:
            headers["Referer"] = referer
        response = self.session.get(
            url,
            headers=headers,
            timeout=self.timeout,
            allow_redirects=True,
        )
        self._raise_for_status(response, url)
        text = self._decode(response)
        if "正在验证访问" in text and "ccguard" in text:
            match = re.search(r'document\.cookie=["\']ccguard=([^;"\']+)', text)
            if not match:
                raise ValueError(f"access guard failed: {url}")
            host = urlparse(url).hostname
            self.session.cookies.set("ccguard", match.group(1), domain=host, path="/")
            refreshed = self.session.get(
                url,
                headers=headers,
                timeout=self.timeout,
                allow_redirects=True,
            )
            self._raise_for_status(refreshed, url)
            text = self._decode(refreshed)
            if "正在验证访问" in text:
                raise ValueError(f"access guard retry failed: {url}")
        if not text or not text.strip():
            raise ValueError(f"empty response: {url}")
        return text

    def _decode(self, response):
        raw = response.content or b""
        if raw.startswith((b"\xff\xfe\x00\x00", b"\x00\x00\xfe\xff")):
            try:
                return raw.decode("utf-32")
            except (LookupError, UnicodeDecodeError):
                pass
        if raw.startswith((b"\xff\xfe", b"\xfe\xff")):
            try:
                return raw.decode("utf-16")
            except (LookupError, UnicodeDecodeError):
                pass
        if len(raw) >= 4 and raw[0:1] == b"<" and raw[1:4] == b"\x00\x00\x00":
            try:
                return raw.decode("utf-32-le")
            except (LookupError, UnicodeDecodeError):
                pass
        if len(raw) >= 4 and raw[0:3] == b"\x00\x00\x00" and raw[3:4] == b"<":
            try:
                return raw.decode("utf-32-be")
            except (LookupError, UnicodeDecodeError):
                pass
        if raw.startswith(b"\xef\xbb\xbf"):
            raw = raw[3:]
        encodings = []
        if response.encoding:
            encodings.append(response.encoding)
        encodings.extend(["utf-8", "gb18030"])
        for encoding in encodings:
            try:
                return raw.decode(encoding, errors="strict")
            except (LookupError, UnicodeDecodeError):
                continue
        return raw.decode("utf-8", errors="ignore")

    def _raise_for_status(self, response, url):
        if response.status_code >= 400:
            raise ValueError(f"HTTP {response.status_code}: {url}")

    def _fix(self, url):
        value = html_lib.unescape(str(url or "").strip())
        if not value:
            return ""
        if value.startswith("//"):
            return "http:" + value
        return urljoin(self.host + "/", value)

    def _html_tree(self, html):
        """把 HTML 交给 lxml 时剥离 BOM/XML 声明，避免 USC-4 编码误判。"""
        if not html:
            return etree.HTML("")
        text = str(html)
        if text.startswith("\ufeff"):
            text = text[1:]
        text = re.sub(
            r"^\s*<\?xml[^>]*\?>\s*",
            "",
            text,
            count=1,
            flags=re.I,
        )
        try:
            parser = etree.HTMLParser(recover=True, encoding="utf-8")
            return etree.fromstring(text.encode("utf-8"), parser=parser)
        except (etree.XMLSyntaxError, ValueError, TypeError) as exc:
            self.log({"action": "html_parse_failed", "error": str(exc)})
            return etree.HTML("")

    def _parse_list(self, html):
        if not html:
            return []
        tree = self._html_tree(html)
        result = []
        items = {}
        for anchor in tree.xpath('//a[contains(@href,"/view/")]'):
            try:
                href = anchor.get("href", "")
                match = re.search(r"/view/(\d+)\.html", href)
                if not match:
                    continue
                vod_id = match.group(1)
                title = anchor.get("title", "").strip()
                if not title:
                    title = self._card_title(anchor)
                if not title:
                    title = self._node_text(anchor)
                pic = self._extract_picture(anchor)
                if vod_id in items:
                    current = items[vod_id]
                    if (
                        (not current["vod_name"] or self._generic_title(current["vod_name"]))
                        and title
                        and not self._generic_title(title)
                    ):
                        current["vod_name"] = title
                    if not current["vod_pic"] and pic:
                        current["vod_pic"] = self._proxy_picture(pic)
                    continue
                items[vod_id] = {
                    "vod_id": vod_id,
                    "vod_name": title,
                    "vod_pic": self._proxy_picture(pic),
                }
            except Exception:
                continue
        for item in items.values():
            if item["vod_name"] and not self._generic_title(item["vod_name"]):
                result.append(item)
        return result

    def _generic_title(self, title):
        value = " ".join(str(title or "").split())
        return value in ("查看详情", "详情", "播放", "立即播放", "高清", "正片")

    def _card_title(self, anchor):
        """从最近卡片容器获取标题，避免详情链接本身没有 title 时丢条目。"""
        parent = anchor.getparent()
        if parent is None:
            return ""
        candidates = parent.xpath(
            './/a[contains(@href,"/view/")]/@title | .//h3//text() | .//h4//text()'
        )
        for value in candidates:
            title = " ".join(str(value).split())
            if title:
                return title
        return self._node_text(parent)

    def _extract_picture(self, anchor):
        """从卡片详情链接或其最近容器提取真实封面 URL。"""
        candidates = [anchor]
        parent = anchor.getparent()
        if parent is not None:
            candidates.append(parent)
        for node in candidates:
            for attr in ("data-original", "data-src", "data-lazy-src", "data-url"):
                value = node.get(attr, "")
                if value:
                    picture = self._normalize_picture(value)
                    if picture:
                        return picture
            images = node.xpath(".//img")
            if images:
                image = images[0]
                for attr in ("data-original", "data-src", "data-lazy-src", "data-url", "src"):
                    value = image.get(attr, "")
                    if value:
                        picture = self._normalize_picture(value)
                        if picture:
                            return picture
            style = node.get("style", "")
            match = re.search(
                r"url\((['\"]?)(https?://[^)'\" ]+)\1\)",
                style,
                re.I,
            )
            if match:
                picture = self._normalize_picture(match.group(2))
                if picture:
                    return picture
        return ""

    def _proxy_picture(self, url):
        """把远程封面包装到本地代理，兼容设备图片加载器。"""
        value = str(url or "").strip()
        if not value or "do=py" in value:
            return value
        try:
            root = str(self.getProxyUrl(True) or "")
        except Exception:
            root = ""
        if not root:
            root = "http://127.0.0.1:9978/proxy?do=py"
        separator = "&" if "?" in root else "?"
        return root + separator + "type=img&url=" + quote(value, safe="")

    def _normalize_picture(self, url):
        value = html_lib.unescape(str(url or "").strip())
        value = value.replace("\\/", "/").replace("\\u002F", "/")
        if not value or value.startswith("data:"):
            return ""
        if value.startswith("//"):
            value = "https:" + value
        value = urljoin(self.host + "/", value)
        parsed = urlparse(value)
        if parsed.scheme not in ("http", "https") or not parsed.netloc:
            return ""
        path = parsed.path.lower()
        if path.endswith(("/load.gif", "/loading.gif", "/placeholder.gif")):
            return ""
        if "qpic.cn" in parsed.netloc.lower():
            query = parsed.query
            if "imageMogr2" in query:
                query = re.sub(r"/format/(?:avif|webp|png)(?:/|$)", "/format/jpg", query)
                if "/format/jpg" not in query:
                    query = query.rstrip("/") + "/format/jpg"
            elif not path.lower().endswith((".jpg", ".jpeg", ".png", ".webp", ".gif")):
                query = "imageMogr2/format/jpg"
            value = parsed._replace(query=query).geturl()
        elif parsed.scheme == "http":
            https_value = parsed._replace(scheme="https").geturl()
            hostname = parsed.hostname or ""
            if self._https_hosts.get(hostname) is not False:
                response = None
                try:
                    response = self.session.get(
                        https_value,
                        headers={"User-Agent": self.user_agent},
                        timeout=min(self.timeout, 8),
                        allow_redirects=True,
                        stream=True,
                    )
                    if response.status_code < 400:
                        self._https_hosts[hostname] = True
                        value = https_value
                    else:
                        self._https_hosts[hostname] = False
                except Exception:
                    self._https_hosts[hostname] = False
                finally:
                    if response is not None:
                        try:
                            response.close()
                        except Exception:
                            pass
        return value

    def _image_mime(self, data):
        if data[:8] == b"\x89PNG\r\n\x1a\n":
            return "image/png"
        if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
            return "image/webp"
        if data[:6] in (b"GIF87a", b"GIF89a"):
            return "image/gif"
        if data[:3] == b"\xff\xd8\xff":
            return "image/jpeg"
        return ""

    def _parse_sources(self, tree):
        source_names = []
        source_panels = {}
        for anchor in tree.xpath('//ul[contains(@class,"nav-tabs")]/li/a[starts-with(@href,"#")]'):
            href = anchor.get("href", "")
            name = self._node_text(anchor)
            if not href or not name:
                continue
            panel_id = href[1:]
            source_names.append(name)
            source_panels[panel_id] = name

        sources = []
        episode_groups = []
        panels = tree.xpath('//div[contains(@class,"tab-pane") and starts-with(@id,"down")]')
        for panel in panels:
            panel_id = panel.get("id", "")
            episodes = []
            for anchor in panel.xpath('.//a[contains(@href,"/play/")]'):
                title = anchor.get("title", "").strip()
                if not title or title in ("立即播放", "选择播放源"):
                    title = self._node_text(anchor)
                if not title or title in ("立即播放", "选择播放源"):
                    continue
                play_url = self._fix(anchor.get("href", ""))
                if not play_url:
                    continue
                title = title.replace("$", "").replace("#", "")
                episodes.append(f"{title}${play_url}")
            if not episodes:
                continue
            sources.append(source_panels.get(panel_id, f"线路{len(sources) + 1}"))
            episode_groups.append("#".join(episodes))

        if not source_names and episode_groups:
            sources = [f"线路{index + 1}" for index in range(len(episode_groups))]
        if not episode_groups:
            fallback = self._first_value(
                tree,
                '//div[contains(@class,"play-btn")]//a[contains(@href,"/play/")]/@href',
            )
            if fallback:
                sources = ["正片"]
                episode_groups = [f"正片${self._fix(fallback)}"]
        return sources, episode_groups

    def _pagecount(self, html, current_page):
        tree = self._html_tree(html)
        pages = []
        for anchor in tree.xpath("//a[@href]"):
            href = anchor.get("href", "")
            text = self._node_text(anchor)
            match = re.search(r"/list/[^_/]+_(\d+)\.html", href)
            if match:
                pages.append(int(match.group(1)))
            elif text.isdigit():
                pages.append(int(text))
        if pages:
            return max(pages)
        return max(1, current_page)

    def _resolve_media(self, url, depth=0):
        if depth > 3 or not url:
            return ""
        html = self._get(url)
        if not html:
            return ""

        video_url = self._extract_video_url(html)
        if video_url:
            probed = self._probe_media(video_url)
            if probed:
                return probed
            self.log({"action": "media_unavailable", "url": video_url[:160]})
            return ""

        frame = self._extract_iframe(html)
        if not frame:
            return ""
        frame_url = self._fix(frame)
        frame_html = self._get(frame_url, referer=url)

        video_url = self._extract_video_url(frame_html)
        if video_url:
            probed = self._probe_media(video_url)
            if probed:
                return probed
            self.log({"action": "media_unavailable", "url": video_url[:160]})
            return ""

        api_url = self._resolve_player_api(frame_url, frame_html)
        if api_url:
            probed = self._probe_media(api_url)
            if probed:
                return probed
            self.log({"action": "media_unavailable", "url": api_url[:160]})
            return ""

        frame = self._extract_iframe(frame_html)
        if frame:
            return self._resolve_media(self._fix(frame), depth + 1)
        return ""

    def _extract_video_url(self, html):
        candidates = []
        patterns = (
            r'videoUrl\s*=\s*["\']([^"\']+)',
            r'var\s+now\s*=\s*["\']([^"\']+)',
            r'player_data\s*=\s*\{[^{}]*?["\']url["\']\s*:\s*["\']([^"\']+)',
            r'<script[^>]+id=["\']player-data["\'][^>]*>\s*(\{.*?\})\s*</script>',
        )
        for pattern in patterns:
            match = re.search(pattern, html, re.I | re.S)
            if match:
                if pattern.endswith(r'([^\"\']+)') and "player-data" not in pattern:
                    candidates.append(match.group(1))
                else:
                    try:
                        value = json.loads(match.group(1))
                        if isinstance(value, dict) and value.get("url"):
                            candidates.append(value["url"])
                    except (TypeError, ValueError, json.JSONDecodeError):
                        pass

        for pattern in (
            r'https?://[^"\'<>\s]+?\.m3u8(?:\?[^"\'<>\s]*)?',
            r'https?://[^"\'<>\s]+?\.(?:mp4|flv)(?:\?[^"\'<>\s]*)?',
        ):
            candidates.extend(re.findall(pattern, html, re.I))
        for candidate in candidates:
            value = html_lib.unescape(candidate).replace("\\/", "/")
            if value.startswith(("http://", "https://")) and self.isVideoFormat(value):
                return value
        return ""

    def _extract_iframe(self, html):
        match = re.search(r'<iframe[^>]*src=["\']([^"\']+)', html, re.I)
        return match.group(1) if match else ""

    def _resolve_player_api(self, frame_url, html):
        values = {}
        for name in ("Url", "Sign", "From"):
            match = re.search(
                r'const\s+' + name + r'\s*=\s*["\']([^"\']+)',
                html,
                re.I,
            )
            if match:
                values[name] = match.group(1)
        if "Url" not in values or "Sign" not in values:
            return ""
        parsed = urlparse(frame_url)
        api = f"{parsed.scheme}://{parsed.netloc}/player/api.php"
        response = self.session.get(
            api,
            params={
                "url": values["Url"],
                "sign": values["Sign"],
                "t": values.get("From", "m3u8"),
            },
            headers={
                **self.headers,
                "Referer": frame_url,
                "Origin": f"{parsed.scheme}://{parsed.netloc}",
                "X-Requested-With": "XMLHttpRequest",
            },
            timeout=self.timeout,
        )
        self._raise_for_status(response, api)
        data = response.json()
        if not isinstance(data, dict) or int(data.get("code", 0)) != 200:
            return ""
        media_url = html_lib.unescape(str(data.get("url") or ""))
        if media_url.startswith(("http://", "https://")):
            parsed = urlparse(media_url)
            if re.search(r"\.(?:m3u8|mp4|flv|ts)(?:$|[?#])", parsed.path, re.I):
                return media_url
        return ""

    def _probe_media(self, url):
        if not url or not url.startswith(("http://", "https://")):
            return ""
        parsed = urlparse(url)
        if not re.search(r"\.(?:m3u8|mp4|flv|ts)(?:$|[?#])", parsed.path, re.I):
            return ""
        try:
            response = self.session.get(
                url,
                headers={
                    "User-Agent": self.user_agent,
                    "Referer": self.host + "/",
                },
                timeout=self.timeout,
                stream=True,
                allow_redirects=True,
            )
            self._raise_for_status(response, url)
            content_type = response.headers.get("Content-Type", "").lower()
            if (
                "mpegurl" not in content_type
                and "video/" not in content_type
            ):
                content = response.content or b""
                if not content.lstrip().startswith(b"#EXTM3U"):
                    return ""
                return url
            content = response.raw.read(4096, decode_content=True)
            final_url = response.url
            final_path = urlparse(final_url).path.lower()
            is_manifest = (
                final_path.endswith(".m3u8")
                or "mpegurl" in content_type
            )
            if is_manifest:
                if not content.lstrip().startswith(b"#EXTM3U"):
                    return ""
                return response.url
            if "video/" not in content_type and b"ftyp" not in content[4:16]:
                return ""
            return response.url
        except Exception as exc:
            self.log({"action": "media_probe_failed", "url": url[:160], "error": str(exc)})
            return ""

    def _first_text(self, tree, xpath):
        values = tree.xpath(xpath)
        return " ".join("".join(values).split()) if values else ""

    def _first_value(self, tree, *xpaths):
        for xpath in xpaths:
            values = tree.xpath(xpath)
            if values:
                return values[0]
        return ""

    def _node_text(self, node):
        return " ".join("".join(node.xpath(".//text()")).split())

    def _id_list(self, ids):
        if ids is None:
            return []
        if isinstance(ids, (list, tuple, set)):
            return [str(value).strip() for value in ids if str(value).strip()]
        return [str(ids).strip()]

    def _page_number(self, page):
        try:
            return max(1, int(page or 1))
        except (TypeError, ValueError):
            return 1
