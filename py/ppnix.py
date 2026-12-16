# -*- coding: utf-8 -*-

import json
import re
import time
from urllib.parse import quote, unquote, urljoin

from base.spider import Spider as BaseSpider

HOST = "https://www.ppnix.com"
USER_AGENT = (
    "Mozilla/5.0 (Linux; Android 12) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Version/4.0 Chrome/120.0.0.0 Safari/537.36"
)
PAGE_SIZE = 24
HOME_CACHE_SECONDS = 30
SORT_NAMES = {"": "综合", "newstime": "时间", "onclick": "人气", "rating": "评分"}
CLASS_ROWS = (("movie", "电影"), ("tv", "电视剧"))
EXCERPT_FIELDS = {
    "导演": "vod_director",
    "主演": "vod_actor",
    "类型": "vod_class",
    "国家": "vod_area",
    "又名": "vod_en",
    "简介": "vod_content",
}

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

class Spider(BaseSpider):
    def html(self, content):
        return _parse_html(content)


    def init(self, extend=""):
        self.host = HOST
        self._filter_data = {}
        self._home_cache = None
        options = extend if isinstance(extend, dict) else {}
        if isinstance(extend, str) and extend.strip():
            try:
                options = json.loads(extend)
            except ValueError:
                options = {}
        if isinstance(options, dict) and str(options.get("host") or "").startswith("http"):
            self.host = str(options["host"]).rstrip("/")

    def getName(self):
        return "PPnix"

    def homeContent(self, filter):
        result = {
            "class": [{"type_id": tid, "type_name": name} for tid, name in CLASS_ROWS],
            "list": self._home_cards(),
        }
        if filter:
            filters = {}
            for tid, _name in CLASS_ROWS:
                rows = self._filters(tid)
                if rows:
                    filters[tid] = rows
            if filters:
                result["filters"] = filters
        return result

    def homeVideoContent(self):
        return {"list": self._home_cards()}

    def categoryContent(self, tid, pg, filter, extend):
        if tid not in dict(CLASS_ROWS):
            raise ValueError("未知分类：%s" % tid)
        pg = self._to_page(pg)
        extend = extend if isinstance(extend, dict) else {}
        segment = "-".join((
            self._segment(extend.get("genre")),
            self._segment(extend.get("area")),
            self._segment(extend.get("year")),
            self._page_slot(pg),
            self._segment(extend.get("sort")),
        ))
        html = self._get(self.host + quote("/cn/%s/%s.html" % (tid, segment), safe="/"))
        cards = self._cards(html)
        if not cards and "lists-content" not in html:
            raise ValueError("列表解析失败")
        return {"page": pg, "pagecount": self._pagecount(html), "limit": PAGE_SIZE, "list": cards}

    def searchContent(self, key, quick, pg="1"):
        pg = self._to_page(pg)
        word = str(key or "").strip().replace("-", " ").replace("/", " ")
        if not word:
            return {"page": pg, "pagecount": 1, "limit": PAGE_SIZE, "list": []}
        path = "/cn/search/%s-%s-.html" % (word, self._page_slot(pg))
        html = self._get(self.host + quote(path, safe="/"))
        cards = self._cards(html)
        if not cards and "搜索结果" not in html:
            raise ValueError("搜索结果解析失败")
        return {"page": pg, "pagecount": self._pagecount(html), "limit": PAGE_SIZE, "list": cards}

    def detailContent(self, ids):
        seq = list(ids) if isinstance(ids, (list, tuple)) else [ids]
        items = [self._detail(str(raw).strip()) for raw in seq if str(raw or "").strip()]
        if not items:
            return {"list": [], "msg": "缺少影片 ID"}
        return {"list": items}

    def playerContent(self, flag, id, vipFlags):
        match = re.fullmatch(r"(\d+)@([0-9A-Za-z]+)", str(id or "").strip())
        if not match:
            return {"parse": 0, "msg": "无效的播放标识"}
        direct = "%s/info/m3u8/%s/%s.m3u8" % (self.host, match.group(1), match.group(2))
        # 走本爬虫代理：输出前把相对 key/分片改写为绝对地址（真机 404 根因）
        return {
            "parse": 0,
            "jx": 0,
            "url": self._media_proxy(direct),
            "format": "application/x-mpegURL",
            "header": {"User-Agent": USER_AGENT},
        }

    def isVideoFormat(self, url):
        return str(url or "").split("?", 1)[0].lower().endswith(".m3u8")

    def manualVideoCheck(self):
        return False

    def localProxy(self, param):
        args = self._proxy_param(param)
        kind = str(args.get("type") or args.get("do") or "py").lower()
        target = str(args.get("url") or "").strip()
        if not target.startswith("http"):
            return [404, "text/plain; charset=utf-8", "missing url", {}]
        if kind not in ("m3u8", "media", "py", "proxy"):
            return [404, "text/plain; charset=utf-8", "unsupported type", {}]
        # 改写相对 key/分片为绝对地址，避免播放器挂到壳本地地址后 404
        try:
            text = self._get(target, self.host + "/")
        except ValueError as error:
            return [502, "text/plain; charset=utf-8", str(error), {}]
        if "#EXTM3U" not in text:
            return [502, "text/plain; charset=utf-8", "not a playlist", {}]
        rewritten = self._rewrite_playlist(text, target)
        return [200, "application/vnd.apple.mpegurl", rewritten,
                {"Cache-Control": "no-cache", "Access-Control-Allow-Origin": "*"}]

    def proxy(self, param):
        return self.localProxy(param)

    def destroy(self):
        self._filter_data = {}
        self._home_cache = None

    # ---------- 内部实现 ----------

    def _media_proxy(self, target):
        # 播放列表交本爬虫代理改写后再交给播放器，规避相对 key 在壳本地地址下 404
        try:
            root = str(self.getProxyUrl(True))
        except Exception:
            root = "http://127.0.0.1:9978/proxy?do=py"
        sep = "&" if "?" in root else "?"
        return "%s%stype=m3u8&url=%s" % (root, sep, quote(str(target), safe=""))

    @staticmethod
    def _proxy_param(param):
        if isinstance(param, str):
            try:
                param = json.loads(param)
            except ValueError:
                param = {}
        if not isinstance(param, dict):
            return {}
        result = {}
        for key, value in param.items():
            if isinstance(value, (list, tuple)):
                value = value[0] if value else ""
            result[str(key)] = value
        return result

    @staticmethod
    def _rewrite_playlist(text, base):
        # 相对 key（../key）与相对分片按播放列表地址还原为绝对地址
        lines = []
        for raw in text.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
            line = raw.strip()
            if not line:
                continue
            if line.startswith("#"):
                if "URI=" in line:
                    line = re.sub(r'(URI=")([^"]+)(")',
                                  lambda m: m.group(1) + urljoin(base, m.group(2)) + m.group(3),
                                  line)
                lines.append(line)
            else:
                lines.append(urljoin(base, line))
        return "\n".join(lines) + "\n"

    def _home_cards(self):
        now = time.time()
        if self._home_cache and now - self._home_cache[0] < HOME_CACHE_SECONDS:
            return self._home_cache[1]
        cards = self._cards(self._get(self.host + "/cn/"))
        if not cards:
            raise ValueError("首页解析失败")
        cards = cards[:PAGE_SIZE]
        self._home_cache = (now, cards)
        return cards

    def _get(self, url, referer=None):
        headers = {
            "User-Agent": USER_AGENT,
            "Referer": referer or (self.host + "/"),
            "Accept-Language": "zh-CN,zh;q=0.9",
        }
        # 站点偶发超时/502，按现有插件惯例单次重试；其余失败直接抛错
        last = None
        for attempt in range(2):
            try:
                rsp = self.fetch(url, headers=headers, timeout=15)
            except Exception as error:
                last = error
                if attempt == 0:
                    continue
                raise ValueError("请求失败：%s" % last)
            if rsp.status_code in (502, 503) and attempt == 0:
                continue
            if rsp.status_code != 200:
                raise ValueError("HTTP %s" % rsp.status_code)
            text = rsp.text or ""
            if not text.strip():
                raise ValueError("空响应")
            return text
        raise ValueError("请求失败：%s" % last)

    def _cards(self, html):
        tree = self.html(html)
        if tree is None:
            raise ValueError("页面解析失败")
        items, seen = [], set()
        for anchor in tree.xpath('//a[contains(@href, "/cn/movie/") or contains(@href, "/cn/tv/")]'):
            match = re.search(r"/cn/(movie|tv)/(\d+)\.html", anchor.get("href") or "")
            if not match or match.group(2) in seen:
                continue
            imgs = anchor.xpath(".//img")
            name = (imgs[0].get("alt") or "").strip() if imgs else ""
            if not name:
                name = (anchor.get("title") or "").strip() or "".join(anchor.xpath(".//text()")).strip()
            if not name:
                continue
            seen.add(match.group(2))
            item = {
                "vod_id": "%s/%s" % (match.group(1), match.group(2)),
                "vod_name": name,
                "vod_pic": (imgs[0].get("src") or "").strip() if imgs else "",
            }
            cells = anchor.xpath("ancestor::li[1]")
            if cells:
                year = "".join(cells[0].xpath('.//div[contains(@class, "countrie")]//text()')).strip()
                rate = "".join(cells[0].xpath('.//span[contains(@class, "rate")]//text()')).strip()
                if year:
                    item["vod_year"] = year
                if rate:
                    item["vod_remarks"] = rate
            items.append(item)
        return items

    def _detail(self, ident):
        match = re.fullmatch(r"(movie|tv)/(\d+)", ident)
        if not match:
            raise ValueError("无效的影片 ID：%s" % ident)
        kind, num = match.group(1), match.group(2)
        html = self._get(self.host + "/cn/%s/%s.html" % (kind, num))
        tree = self.html(html)
        headings = tree.xpath('//h1[contains(@class, "product-title")]') if tree is not None else []
        if not headings:
            raise ValueError("详情解析失败")
        heading = headings[0]
        plain = "".join(heading.xpath(".//text()"))
        name = (heading.text or "").strip() or plain.strip()
        rates = heading.xpath('.//span[contains(@class, "rate")]/text()')
        pics = tree.xpath('//header[contains(@class, "product-header")]//img/@src')
        params = self._play_params(html)
        if not params:
            raise ValueError("详情缺少播放参数")
        item = {
            "vod_id": ident,
            "vod_name": name,
            "vod_pic": (pics[0] or "").strip() if pics else "",
            "vod_play_from": "PPnix",
            "vod_play_url": "#".join(
                "%s$%s@%s" % (self._episode_label(param), num, param) for param in params
            ),
        }
        year = re.search(r"\((\d{4})\)", plain)
        if year:
            item["vod_year"] = year.group(1)
        if rates and (rates[0] or "").strip():
            item["vod_remarks"] = rates[0].strip()
        for key, value in self._excerpt_fields(tree).items():
            if value:
                item[key] = value
        return item

    @classmethod
    def _excerpt_fields(cls, tree):
        fields = {}
        for cell in tree.xpath('//div[contains(@class, "product-excerpt")]'):
            label = (cell.text or "").strip().rstrip("：:").strip()
            key = EXCERPT_FIELDS.get(label)
            if not key:
                continue
            spans = cell.xpath(".//span")
            if not spans:
                continue
            value = " ".join("".join(span.itertext()).strip() for span in spans).strip()
            if value:
                fields[key] = value
        return fields

    @staticmethod
    def _play_params(html):
        found = re.search(r"m3u8=\[([^\]]*)\]", html or "")
        if not found:
            return []
        return [a or b for a, b in re.findall(r"'([^']*)'|\"([^\"]*)\"", found.group(1))]

    @staticmethod
    def _episode_label(param):
        if param == "1080P":
            return "正片"
        if param.isdigit():
            return "第%s集" % param
        return param

    def _filters(self, kind):
        if kind in self._filter_data:
            data = self._filter_data[kind]
        else:
            data = self._extract_filters(kind) or []
            self._filter_data[kind] = data
        if not data:
            return []
        years = sorted(data["year"], key=lambda v: int(v) if v.isdigit() else 0, reverse=True)
        return [
            {"key": "sort", "name": "排序", "init": "", "value": [
                {"n": SORT_NAMES.get(value, value), "v": value} for value in data["sort"]
            ]},
            {"key": "genre", "name": "类型", "init": "", "value": self._options(data["genre"])},
            {"key": "area", "name": "地区", "init": "", "value": self._options(data["area"])},
            {"key": "year", "name": "年份", "init": "", "value": self._options(years)},
        ]

    @staticmethod
    def _options(values):
        return [{"n": "全部", "v": ""}] + [{"n": value, "v": value} for value in values]

    def _extract_filters(self, kind):
        try:
            html = self._get(self.host + "/cn/%s/" % kind)
        except ValueError:
            return None
        data = {"sort": [""], "genre": [], "area": [], "year": []}
        seen = {"sort": {""}, "genre": set(), "area": set(), "year": set()}
        fields = (("genre", 0), ("area", 1), ("year", 2), ("sort", 4))
        for href in re.findall(r'href="(/cn/%s/[^"]+\.html)"' % kind, html):
            seg = unquote(href.rsplit("/", 1)[-1])
            if seg.endswith(".html"):
                seg = seg[:-5]
            parts = seg.split("-")
            if len(parts) != 5:
                continue
            for key, index in fields:
                value = parts[index].strip()
                if value and value not in seen[key]:
                    seen[key].add(value)
                    data[key].append(value)
        if not data["genre"] and not data["area"] and not data["year"]:
            return None
        return data

    @staticmethod
    def _pagecount(html):
        html = html or ""
        tail = re.search(r'-(\d+)-\.html"[^>]*>\s*尾页', html)
        if tail:
            return int(tail.group(1)) + 1
        pages = [int(value) for value in re.findall(r'-\d+-\.html">\s*(\d+)\s*</a>', html)]
        active = re.search(r'<li class="active"><span>(\d+)</span>', html)
        if active:
            pages.append(int(active.group(1)))
        return max(pages) if pages else 1

    @staticmethod
    def _page_slot(pg):
        return "" if pg <= 1 else str(pg - 1)

    @staticmethod
    def _to_page(pg):
        try:
            page = int(pg)
        except (TypeError, ValueError):
            page = 1
        return page if page >= 1 else 1

    @staticmethod
    def _segment(value):
        return str(value or "").strip()
