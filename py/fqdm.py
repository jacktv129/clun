#!/usr/bin/python
# -*- coding: utf-8 -*-
import re, json, base64, requests, urllib.parse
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
from base.spider import Spider


class Spider(Spider):
    def getName(self):
        return "番茄动漫"

    def init(self, extend=""):
        self.host = "https://www.fqdm.cc"
        self.ua = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36"
        self.headers = {"User-Agent": self.ua, "Referer": self.host + "/"}
        self.playHeaders = {"User-Agent": self.ua, "Referer": self.host + "/", "Accept": "*/*"}
        self.categories = [
            {"type_id": "1", "type_name": "日韩动漫"},
            {"type_id": "2", "type_name": "国产动漫"},
            {"type_id": "3", "type_name": "港台动漫"},
            {"type_id": "4", "type_name": "欧美动漫"},
            {"type_id": "5", "type_name": "动漫综合"},
        ]
        self.pageCache = {}

    def _get(self, url):
        try:
            r = requests.get(url, headers=self.headers, timeout=15)
            r.encoding = "utf-8"
            return r.text
        except:
            return None

    def _fix(self, u):
        if not u:
            return ""
        if u.startswith("//"):
            return "https:" + u
        return self.host + u if u.startswith("/") else u

    def _first(self, node, xpaths):
        for xp in xpaths:
            for v in node.xpath(xp):
                v = v.strip() if isinstance(v, str) else v
                if v and "load.gif" not in v and "errorpic" not in v:
                    return v
        return ""

    def _text(self, node):
        return re.sub(r"\s+", "", "".join(node.xpath(".//text()[not(parent::small)]")))

    def _cls(self, name):
        return f'contains(concat(" ", normalize-space(@class), " "), " {name} ")'

    def _parseList(self, html):
        if not html:
            return []
        tree = etree.HTML(html)
        items, seen = [], set()
        for a in tree.xpath('//a[contains(@href,"/vod/detail/id/")]'):
            m = re.search(r"/detail/id/(\d+)", a.get("href", ""))
            if not m or m.group(1) in seen:
                continue
            txt = re.sub(r"\s+", " ", "".join(a.xpath(".//text()"))).strip()
            name = (a.get("title") or "").strip()
            if not name:
                name = self._first(a, [
                    './/strong//text()',
                    'following-sibling::*//*[contains(@class,"module-card-item-title")]//text()',
                ])
            if not name:
                name = txt
            if not name or a.xpath("ancestor::h1|ancestor::h2"):
                continue
            seen.add(m.group(1))
            pic = self._first(a, [
                './/img/@data-original', './/img/@data-src', './/img/@src',
                'ancestor::*[position()<=2][not(self::body or self::html)]//img/@data-original',
                'ancestor::*[position()<=2][not(self::body or self::html)]//img/@data-src',
                'ancestor::*[position()<=2][not(self::body or self::html)]//img/@src',
            ])
            remark = self._first(a, ['.//div[contains(@class,"module-item-note")]/text()'])
            if not remark:
                remark = re.sub(r"豆瓣:[\d.]+分|^\d+\s*", "", txt.replace(name, "")).strip()
            items.append({"vod_id": m.group(1), "vod_name": name, "vod_pic": self._fix(pic), "vod_remarks": remark})
        return items

    def homeContent(self, filter):
        return {"class": self.categories, "list": self._parseList(self._get(self.host + "/")), "filters": {}}

    def homeVideoContent(self):
        return {"list": self._parseList(self._get(self.host + "/"))}

    def categoryContent(self, tid, pg, filter, extend):
        pg = int(pg) if str(pg).isdigit() else 1
        url = f"{self.host}/index.php/vod/type/id/{tid}.html" if pg == 1 else f"{self.host}/index.php/vod/type/id/{tid}/page/{pg}.html"
        vodList = self._parseList(self._get(url))
        sign = ",".join(v["vod_id"] for v in vodList)
        if sign and sign == self.pageCache.get(str(tid)):
            vodList = []
        else:
            self.pageCache[str(tid)] = sign
        return {"page": pg, "pagecount": 1, "limit": len(vodList) or 20, "total": 999, "list": vodList}

    def _episodes(self, tree):
        nodes = tree.xpath(f'//a[{self._cls("module-play-list-link")}]')
        if not nodes:
            nodes = [a for a in tree.xpath('//a[contains(@href,"/vod/play/id/")]')
                     if not re.search(r"tab-item|swiper-slide", a.get("class") or "")]
        sidOrder, playMap, seen = [], {}, set()
        for a in nodes:
            m = re.search(r"/play/id/\d+/sid/(\d+)/nid/(\d+)", a.get("href", ""))
            if not m:
                continue
            sid, nid = m.group(1), m.group(2)
            if (sid, nid) in seen:
                continue
            title = re.sub(r"\s+", "", "".join(a.xpath(".//span/text()"))) or self._text(a)
            if not title or "立即播放" in title or "立刻播放" in title:
                continue
            seen.add((sid, nid))
            if sid not in playMap:
                playMap[sid] = []
                sidOrder.append(sid)
            playMap[sid].append(f"{title}${self._fix(a.get('href', ''))}")
        return sidOrder, playMap

    def _sourceNames(self, tree, sidOrder):
        tabs = tree.xpath(f'//*[{self._cls("module-tab-item")} and {self._cls("tab-item")}]') or tree.xpath(f'//*[{self._cls("tab-item")}]')
        nameMap, noHref = {}, []
        for t in tabs:
            txt = self._text(t)
            if not txt:
                continue
            m = re.search(r"/sid/(\d+)/", t.get("href", "") or "")
            if m:
                nameMap.setdefault(m.group(1), txt)
            elif txt not in noHref:
                noHref.append(txt)
        rest = [s for s in sidOrder if s not in nameMap]
        for i, s in enumerate(rest):
            if i < len(noHref):
                nameMap[s] = noHref[i]
        return [nameMap.get(s) or f"线路{s}" for s in sidOrder]

    def detailContent(self, ids):
        vid = str(ids[0]).split("/")[-1].replace(".html", "")
        html = self._get(f"{self.host}/index.php/vod/detail/id/{vid}.html")
        if not html:
            return {"list": []}
        tree = etree.HTML(html)
        name = re.sub(r"\s+", " ", "".join(tree.xpath("//h1//text()"))).strip()
        pic = (re.search(r"vod_pic\s*=\s*'([^']+)'", html) or re.search(r"vod_image\s*=\s*'([^']+)'", html))
        pic = pic.group(1) if pic else self._first(tree, [
            '//div[contains(@class,"module-item-pic")]//img/@data-original',
            '//img[contains(@class,"lazyload")]/@data-original',
            '//meta[@property="og:image"]/@content',
        ])
        desc = ""
        m = re.search(r"vod_content\s*=\s*'([^']+)'", html)
        if m:
            try:
                desc = base64.b64decode(m.group(1)).decode("utf-8", "ignore").strip()
            except:
                desc = ""
        if not desc:
            desc = self._first(tree, ['//meta[@name="description"]/@content'])
        year = self._first(tree, ['//div[contains(@class,"module-info-tag-link")]/a[contains(@href,"/year/")]/text()'])
        area = self._first(tree, ['//div[contains(@class,"module-info-tag-link")]/a[contains(@href,"/area/")]/text()'])
        sidOrder, playMap = self._episodes(tree)
        froms = self._sourceNames(tree, sidOrder)
        urls = ["#".join(playMap[s]) for s in sidOrder]
        return {"list": [{
            "vod_id": vid,
            "vod_name": name,
            "vod_pic": self._fix(pic),
            "vod_year": year,
            "vod_area": area,
            "vod_content": desc,
            "vod_play_from": "$$$".join(froms),
            "vod_play_url": "$$$".join(urls),
        }]}

    def _searchContent_raw(self, key, quick, pg="1"):
        pg = int(pg) if str(pg).isdigit() else 1
        url = f"{self.host}/index.php/vod/search/page/{pg}/wd/{urllib.parse.quote(key)}.html"
        return {"list": self._parseList(self._get(url)), "page": pg}

    def _play_headers(self, u):
        """播放请求头：Referer 动态替换为播放链接自身的源站域名。
        m3u8 CDN 防盗链常校验 Referer 必须匹配自身域名，只用站点域名会被 403。"""
        hdrs = dict(self.playHeaders)
        try:
            if str(u).startswith("http"):
                p = urllib.parse.urlparse(u)
                if p.netloc:
                    hdrs["Referer"] = f"{p.scheme}://{p.netloc}/"
        except Exception:
            pass
        return hdrs

    def playerContent(self, flag, id, vipFlags):
        url = id if str(id).startswith("http") else self.host + str(id)
        html = self._get(url) or ""
        idx = html.find("player_aaaa")
        seg = html[idx:idx + 4000] if idx >= 0 else ""
        playUrl, enc = "", "0"
        m = re.search(r"player_aaaa\s*=\s*(\{.*?\})\s*</script>", seg, re.S) or re.search(r"player_aaaa\s*=\s*(\{.*\})", seg)
        if m:
            try:
                cfg = json.loads(m.group(1))
                playUrl, enc = cfg.get("url", ""), str(cfg.get("encrypt", "0"))
            except:
                playUrl = ""
        if not playUrl:
            m2 = re.search(r'"url"\s*:\s*"(.*?)"', seg)
            playUrl = m2.group(1).replace("\\/", "/") if m2 else ""
        try:
            if enc == "1":
                playUrl = urllib.parse.unquote(playUrl)
            elif enc == "2":
                playUrl = urllib.parse.unquote(base64.b64decode(playUrl).decode("utf-8"))
        except:
            pass
        if playUrl and re.search(r"\.(m3u8|mp4|flv|mkv|ts)(\?|$)", playUrl.split("#")[0], re.I):
            return {"parse": 0, "url": playUrl, "header": self._play_headers(playUrl)}
        return {"parse": 1, "url": playUrl if str(playUrl).startswith("http") else url, "header": self._play_headers(playUrl)}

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
