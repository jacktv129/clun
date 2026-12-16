# -*- coding: utf-8 -*-
# @Author  : Doubebly
# @Time    : 2025/3/22 21:03
import json
import sys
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
    from lxml import etree, html
except Exception:
    etree = _EtreeShim; html = _HtmlShim
import re
sys.path.append('..')
from base.spider import Spider


class Spider(Spider):
    def getName(self):
        return "爱瓜TV"

    def init(self, extend):
        self.home_url = 'https://aigua8.com'
        self.headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/114.0.0.0 Safari/537.36",
            "Referer": "https://aigua8.com/",
        }
        self.image_domain = "https://vres.wbadl.cn"  # 圖片域名

        self.default_play_url = 'https://sf1-cdn-tos.huoshanstatic.com/obj/media-fe/xgplayer_doc_video/mp4/xgplayer-demo-720p.mp4'

    def getDependence(self):
        return []

    def isVideoFormat(self, url):
        pass

    def manualVideoCheck(self):
        pass

    def homeContent(self, filter):
        result = {
            'class': [
                {'type_id': '2', 'type_name': '电视剧'},
                {'type_id': '1', 'type_name': '电影'},
                {'type_id': '3', 'type_name': '综艺'},
                {'type_id': '4', 'type_name': '动漫'},
                {'type_id': '32', 'type_name': '纪录片'}
            ],
            'filters': {
                '1': [  # 电影筛选条件
                    {'name': '剧情', 'key': 'class', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '魔幻', 'v': '179'},
                        {'n': '动作', 'v': '154'},
                        {'n': '科幻', 'v': '159'},
                        {'n': '惊悚', 'v': '156'},
                        {'n': '犯罪', 'v': '157'},
                        {'n': '剧情', 'v': '161'},
                        {'n': '悬疑', 'v': '160'},
                        {'n': '奇幻', 'v': '226'},
                        {'n': '爱情', 'v': '155'},
                        {'n': '战争', 'v': '164'},
                        {'n': '恐怖', 'v': '169'},
                        {'n': '喜剧', 'v': '153'},
                        {'n': '冒险', 'v': '280'},
                        {'n': '灾难', 'v': '281'},
                        {'n': '歌舞', 'v': '282'},
                        {'n': '动画', 'v': '283'},
                        {'n': '经典', 'v': '284'},
                        {'n': '同性', 'v': '285'},
                        {'n': '网络电影', 'v': '286'},
                        {'n': '其他', 'v': '178'}
                    ]},
                    {'name': '地区', 'key': 'area', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '大陆', 'v': '18'},
                        {'n': '日本', 'v': '24'},
                        {'n': '香港', 'v': '20'},
                        {'n': '韩国', 'v': '21'},
                        {'n': '台湾', 'v': '23'},
                        {'n': '英国', 'v': '22'},
                        {'n': '东南亚', 'v': '29'},
                        {'n': '欧美', 'v': '19'},
                        {'n': '其它', 'v': '30'}
                    ]},
                    {'name': '年份', 'key': 'year', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '2025', 'v': '131'},
                        {'n': '2024', 'v': '130'},
                        {'n': '2023', 'v': '129'},
                        {'n': '2022', 'v': '21'},
                        {'n': '2021', 'v': '22'},
                        {'n': '2020', 'v': '23'},
                        {'n': '2019', 'v': '24'},
                        {'n': '2018', 'v': '25'},
                        {'n': '2017', 'v': '26'},
                        {'n': '2016', 'v': '27'},
                        {'n': '2015', 'v': '28'},
                        {'n': '2014', 'v': '29'},
                        {'n': '2013', 'v': '30'},
                        {'n': '2012', 'v': '31'},
                        {'n': '2011', 'v': '32'},
                        {'n': '2010', 'v': '33'},
                        {'n': '2009', 'v': '34'},
                        {'n': '2008', 'v': '35'},
                        {'n': '更早', 'v': '127'}
                    ]},
                    {'name': '状态', 'key': 'status', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '完结', 'v': '1'},
                        {'n': '更新中', 'v': '2'}
                    ]},
                    {'name': '排序', 'key': 'by', 'value': [
                        {'n': '添加时间', 'v': 'new'},
                        {'n': '人气高低', 'v': 'hot'},
                        {'n': '评分高低', 'v': 'score'}
                    ]}
                ],
                '2': [  # 电视剧筛选条件
                    {'name': '剧情', 'key': 'class', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '短剧', 'v': '364'},
                        {'n': '偶像', 'v': '251'},
                        {'n': '爱情', 'v': '252'},
                        {'n': '言情', 'v': '253'},
                        {'n': '古装', 'v': '254'},
                        {'n': '历史', 'v': '255'},
                        {'n': '玄幻', 'v': '256'},
                        {'n': '谍战', 'v': '257'},
                        {'n': '历险', 'v': '258'},
                        {'n': '都市', 'v': '259'},
                        {'n': '科幻', 'v': '260'},
                        {'n': '军旅', 'v': '261'},
                        {'n': '喜剧', 'v': '262'},
                        {'n': '武侠', 'v': '263'},
                        {'n': '江湖', 'v': '264'},
                        {'n': '罪案', 'v': '265'},
                        {'n': '青春', 'v': '266'},
                        {'n': '家庭', 'v': '267'},
                        {'n': '战争', 'v': '268'},
                        {'n': '悬疑', 'v': '269'},
                        {'n': '穿越', 'v': '270'},
                        {'n': '宫廷', 'v': '271'},
                        {'n': '神话', 'v': '272'},
                        {'n': '商战', 'v': '273'},
                        {'n': '警匪', 'v': '274'},
                        {'n': '动作', 'v': '275'},
                        {'n': '惊悚', 'v': '276'},
                        {'n': '剧情', 'v': '277'},
                        {'n': '同性', 'v': '278'},
                        {'n': '奇幻', 'v': '279'},
                        {'n': '其他', 'v': '231'}
                    ]},
                    {'name': '地区', 'key': 'area', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '大陆', 'v': '18'},
                        {'n': '日本', 'v': '24'},
                        {'n': '香港', 'v': '20'},
                        {'n': '韩国', 'v': '21'},
                        {'n': '台湾', 'v': '23'},
                        {'n': '英国', 'v': '22'},
                        {'n': '东南亚', 'v': '29'},
                        {'n': '欧美', 'v': '19'},
                        {'n': '其它', 'v': '30'}
                    ]},
                    {'name': '年份', 'key': 'year', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '2025', 'v': '131'},
                        {'n': '2024', 'v': '130'},
                        {'n': '2023', 'v': '129'},
                        {'n': '2022', 'v': '21'},
                        {'n': '2021', 'v': '22'},
                        {'n': '2020', 'v': '23'},
                        {'n': '2019', 'v': '24'},
                        {'n': '2018', 'v': '25'},
                        {'n': '2017', 'v': '26'},
                        {'n': '2016', 'v': '27'},
                        {'n': '2015', 'v': '28'},
                        {'n': '2014', 'v': '29'},
                        {'n': '2013', 'v': '30'},
                        {'n': '2012', 'v': '31'},
                        {'n': '2011', 'v': '32'},
                        {'n': '2010', 'v': '33'},
                        {'n': '2009', 'v': '34'},
                        {'n': '2008', 'v': '35'},
                        {'n': '更早', 'v': '127'}
                    ]},
                    {'name': '状态', 'key': 'status', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '完结', 'v': '1'},
                        {'n': '更新中', 'v': '2'}
                    ]},
                    {'name': '排序', 'key': 'by', 'value': [
                        {'n': '添加时间', 'v': 'new'},
                        {'n': '人气高低', 'v': 'hot'},
                        {'n': '评分高低', 'v': 'score'}
                    ]}
                ],
                '3': [  # 综艺筛选条件
                    {'name': '类型', 'key': 'class', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '生活', 'v': '229'},
                        {'n': '脱口秀', 'v': '228'},
                        {'n': '真人秀', 'v': '227'},
                        {'n': '访谈', 'v': '168'},
                        {'n': '选秀', 'v': '287'},
                        {'n': '网综', 'v': '288'},
                        {'n': '搞笑', 'v': '289'},
                        {'n': '竞技', 'v': '290'},
                        {'n': '情感', 'v': '291'},
                        {'n': '演唱会', 'v': '292'},
                        {'n': '晚会', 'v': '293'},
                        {'n': '其他', 'v': '232'}
                    ]},
                    {'name': '地区', 'key': 'area', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '大陆', 'v': '18'},
                        {'n': '日本', 'v': '24'},
                        {'n': '香港', 'v': '20'},
                        {'n': '韩国', 'v': '21'},
                        {'n': '台湾', 'v': '23'},
                        {'n': '东南亚', 'v': '29'},
                        {'n': '欧美', 'v': '19'},
                        {'n': '其它', 'v': '30'}
                    ]},
                    {'name': '年份', 'key': 'year', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '2025', 'v': '131'},
                        {'n': '2024', 'v': '130'},
                        {'n': '2023', 'v': '129'},
                        {'n': '2022', 'v': '21'},
                        {'n': '2021', 'v': '22'},
                        {'n': '2020', 'v': '23'},
                        {'n': '2019', 'v': '24'},
                        {'n': '2018', 'v': '25'},
                        {'n': '2017', 'v': '26'},
                        {'n': '2016', 'v': '27'},
                        {'n': '2015', 'v': '28'},
                        {'n': '2014', 'v': '29'},
                        {'n': '2013', 'v': '30'},
                        {'n': '2012', 'v': '31'},
                        {'n': '2011', 'v': '32'},
                        {'n': '2010', 'v': '33'},
                        {'n': '2009', 'v': '34'},
                        {'n': '2008', 'v': '35'},
                        {'n': '更早', 'v': '127'}
                    ]},
                    {'name': '状态', 'key': 'status', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '完结', 'v': '1'},
                        {'n': '更新中', 'v': '2'}
                    ]},
                    {'name': '排序', 'key': 'by', 'value': [
                        {'n': '添加时间', 'v': 'new'},
                        {'n': '人气高低', 'v': 'hot'},
                        {'n': '评分高低', 'v': 'score'}
                    ]}
                ],
                '4': [  # 动漫筛选条件
                    {'name': '类型', 'key': 'class', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '儿童', 'v': '363'},
                        {'n': '格斗', 'v': '167'},
                        {'n': '热血', 'v': '165'},
                        {'n': '机战', 'v': '166'},
                        {'n': '少女', 'v': '294'},
                        {'n': '竞技', 'v': '295'},
                        {'n': '科幻', 'v': '296'},
                        {'n': '爆笑', 'v': '297'},
                        {'n': '推理', 'v': '298'},
                        {'n': '魔幻', 'v': '299'},
                        {'n': '冒险', 'v': '300'},
                        {'n': '恋爱', 'v': '301'},
                        {'n': '校园', 'v': '302'},
                        {'n': '治愈', 'v': '303'},
                        {'n': '泡面', 'v': '304'},
                        {'n': '穿越', 'v': '305'},
                        {'n': '灵异', 'v': '306'},
                        {'n': '耽美', 'v': '307'},
                        {'n': '剧场版', 'v': '308'},
                        {'n': '其他', 'v': '170'}
                    ]},
                    {'name': '地区', 'key': 'area', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '大陆', 'v': '18'},
                        {'n': '日本', 'v': '24'},
                        {'n': '香港', 'v': '20'},
                        {'n': '韩国', 'v': '21'},
                        {'n': '台湾', 'v': '23'},
                        {'n': '英国', 'v': '22'},
                        {'n': '东南亚', 'v': '29'},
                        {'n': '欧美', 'v': '19'},
                        {'n': '其它', 'v': '30'}
                    ]},
                    {'name': '年份', 'key': 'year', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '2025', 'v': '131'},
                        {'n': '2024', 'v': '130'},
                        {'n': '2023', 'v': '129'},
                        {'n': '2022', 'v': '21'},
                        {'n': '2021', 'v': '22'},
                        {'n': '2020', 'v': '23'},
                        {'n': '2019', 'v': '24'},
                        {'n': '2018', 'v': '25'},
                        {'n': '2017', 'v': '26'},
                        {'n': '2016', 'v': '27'},
                        {'n': '2015', 'v': '28'},
                        {'n': '2014', 'v': '29'},
                        {'n': '2013', 'v': '30'},
                        {'n': '2012', 'v': '31'},
                        {'n': '2011', 'v': '32'},
                        {'n': '2010', 'v': '33'},
                        {'n': '2009', 'v': '34'},
                        {'n': '2008', 'v': '35'},
                        {'n': '更早', 'v': '127'}
                    ]},
                    {'name': '状态', 'key': 'status', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '完结', 'v': '1'},
                        {'n': '更新中', 'v': '2'}
                    ]},
                    {'name': '排序', 'key': 'by', 'value': [
                        {'n': '添加时间', 'v': 'new'},
                        {'n': '人气高低', 'v': 'hot'},
                        {'n': '评分高低', 'v': 'score'}
                    ]}
                ],
                '32': [  # 纪录片筛选条件
                    {'name': '类型', 'key': 'class', 'value': [
                        {'n': '全部', 'v': '0'}  # HTML未提供具体类型，仅保留“全部”
                    ]},
                    {'name': '地区', 'key': 'area', 'value': [
                        {'n': '全部', 'v': '0'}  # HTML未提供具体地区，仅保留“全部”
                    ]},
                    {'name': '年份', 'key': 'year', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '2025', 'v': '131'},
                        {'n': '2024', 'v': '130'},
                        {'n': '2023', 'v': '129'},
                        {'n': '2022', 'v': '21'},
                        {'n': '2021', 'v': '22'},
                        {'n': '2020', 'v': '23'},
                        {'n': '2019', 'v': '24'},
                        {'n': '2018', 'v': '25'},
                        {'n': '2017', 'v': '26'},
                        {'n': '2016', 'v': '27'},
                        {'n': '2015', 'v': '28'},
                        {'n': '2014', 'v': '29'},
                        {'n': '2013', 'v': '30'},
                        {'n': '2012', 'v': '31'},
                        {'n': '2011', 'v': '32'},
                        {'n': '2010', 'v': '33'},
                        {'n': '2009', 'v': '34'},
                        {'n': '2008', 'v': '35'},
                        {'n': '更早', 'v': '127'}
                    ]},
                    {'name': '状态', 'key': 'status', 'value': [
                        {'n': '全部', 'v': '0'},
                        {'n': '完结', 'v': '1'},
                        {'n': '更新中', 'v': '2'}
                    ]},
                    {'name': '排序', 'key': 'by', 'value': [
                        {'n': '添加时间', 'v': 'new'},
                        {'n': '人气高低', 'v': 'hot'},
                        {'n': '评分高低', 'v': 'score'}
                    ]}
                ]
            }
        }
        # print(f"Debug homeContent: {result}")
        return result

    def homeVideoContent(self):
        d = []
        try:
            res = requests.get(self.home_url, headers=self.headers)
            res.encoding = 'utf-8'  # 根据实际情况设置编码
            root = etree.HTML(res.text.encode('utf-8'))
            data_list = root.xpath('//div[@class="video-box-new"]/div[@class="Movie-list"]')
            for i in data_list:
                d.append(
                    {
                        'vod_id': i.xpath('./a[@class="Movie movie-height"]/@href')[0].split('=')[-1],
                        'vod_name': i.xpath('./a[2]/text()')[0].strip(),
                        'vod_pic': i.xpath('./a[1]/img/@originalsrc')[0],
                        'vod_remarks': i.xpath('./div[@class="Movie-type02"]/div[2]/text()')[0].strip()
                    }
                )
            return {'list': d, 'parse': 0, 'jx': 0}
        except Exception as e:
            print(e)
            return {'list': d, 'parse': 0, 'jx': 0}

    def _categoryContent_raw(self, cid, page, filter, ext):
        _class = ext.get('class', '0')  # 剧情/类型
        _area = ext.get('area', '0')  # 地区
        _year = ext.get('year', '0')  # 年份
        _status = ext.get('status', '0')  # 状态
        _by = ext.get('by', 'new')  # 排序

        url = self.home_url + f'/video/refresh-cate?page_num={page}&sorttype=desc&channel_id={cid}&tag={_class}&area={_area}&year={_year}&status={_status}&sort={_by}&page_size=28'
        d = []
        try:
            res = requests.get(url, headers=self.headers)
            data_list = res.json()['data']['list']
            for i in data_list:
                d.append(
                    {
                        'vod_id': i['video_id'],
                        'vod_name': i['video_name'],
                        'vod_pic': i['cover'],
                        'vod_remarks': i['flag'],
                    }
                )
            return {'list': d, 'parse': 0, 'jx': 0}
        except Exception as e:
            print(e)
            return {'list': d, 'parse': 0, 'jx': 0}

    def detailContent(self, did):
        ids = did[0]
        video_list = []
        url = self.home_url + f'/video/detail?video_id={ids}'
        try:
            res = requests.get(url, headers=self.headers)
            root = etree.HTML(res.text.encode('utf-8'))
            # vod_play_from_list = root.xpath('//span[@class="source-item-label"]/text()')
            vod_play_from = '$$$'.join(['书生玩剣ⁱ·*₁＇', '名妓读经ⁱ·*₁＇', '将军作文ⁱ·*₁＇'])
            # 电视剧
            play_list1 = root.xpath('//ul[contains(@class, "qy-episode-num")]')
            # print(play_list1)
            # 电影
            # play_list2 = root.xpath('//ul[contains(@class, "qy-play-list")]')
            play_list2 = root.xpath('//ul[@id="srctab-1"]')
            # print(play_list2)
            vod_play_url_list = []
            if len(play_list1) > 0:
                play_list = play_list1[:-1]
                # print(play_list)

            elif len(play_list2) > 0:
                play_list = play_list2
                # print(play_list)
            else:
                play_list = []

            for i in play_list:
                name_list1 = i.xpath('.//div[@class="select-link"]/text()')
                name_list2 = i.xpath('.//span[@class="title-link"]/text()')
                name_list3 = i.xpath('./li/text()')
                # print(name_list1)
                # print(name_list2)
                # print(name_list3)
                # print(name_list1 + name_list2 + name_list3)
                name_list = name_list1 + name_list2 + name_list3
                url_list = i.xpath('./li/@data-chapter-id')
                vod_play_url_list.append(
                    '#'.join([_name.strip() + '$' + f'{ids}-{_url}' for _name, _url in zip(name_list, url_list)])
                )


            # print(vod_play_url_list*3)
            vod_play_url = '$$$'.join(vod_play_url_list*3)
            # print(vod_play_url_list)
            video_list.append({
                'type_name': '',
                'vod_id': ids,
                'vod_name': '',
                'vod_remarks': '',
                'vod_year': '',
                'vod_area': '',
                'vod_actor': '',
                'vod_director': '',
                'vod_content': '',
                'vod_play_from': vod_play_from,
                'vod_play_url': vod_play_url
            })
            return {"list": video_list, 'parse': 0, 'jx': 0}

        except Exception as e:
            print(f"Error in detailContent: {e}")
            return {'list': [], 'msg': str(e)}

    def _searchContent_raw(self, key, quick, page='1'):
        if str(page) != '1':
            return {'list': [], 'parse': 0, 'jx': 0}
        url = f'{self.home_url}/video/refresh-video?page_num=1&sorttype=desc&page_size=28&tvNum=7&sort=new&keyword={key}'
        d = []
        try:
            res = requests.get(url, headers=self.headers)
            res.encoding = 'utf-8'
            root = etree.HTML(res.text)
            data_list = root.xpath('//div[@class="SSbox"]')
            for i in data_list:
                d.append(
                    {
                        'vod_id': i.xpath('./a/@href')[0].split('=')[-1],
                        'vod_name': ''.join(i.xpath('.//span/text()')),
                        'vod_pic': i.xpath('./a/img/@originalsrc')[0],
                        'vod_remarks': i.xpath('.//div[@class="SSjgTitle"]/text()')[0],
                    }
                )
            return {'list': d, 'parse': 0, 'jx': 0}
        except Exception as e:
            print(f"Error in searchContent: {e}")
            return {'list': [], 'parse': 0, 'jx': 0}

    def playerContent(self, flag, pid, vipFlags):
        url = 'https://aigua1.com/video/play-url?videoId=230907&sourceId=0&citycode=HKG&chapterId=2916522'
        a = pid.split('-')
        videoId = a[0]
        chapterId = a[1]
        url = self.home_url + f'/video/play-url?videoId={videoId}&sourceId=0&citycode=HKG&chapterId={chapterId}'
        try:
            res = requests.get(url, headers=self.headers)
            play_url_list = res.json()['data']['urlinfo']['resource_url']
            if flag == '线路一':
                play_url = play_url_list['1']
                pass
            elif flag == '线路二':
                play_url = play_url_list['16']
            else:
                play_url = play_url_list['21']
            return {'url': play_url, 'parse': 0, 'jx': 0, 'header': self.headers}
        except Exception as e:
            print(f"Error in playerContent: {e}")
            return {'url': self.default_play_url, 'parse': 0, 'jx': 0}

    def localProxy(self, params):
        pass

    def destroy(self):
        return '正在Destroy'

    def get_data(self):
        url = self.home_url + 'https://aigua1.com/video/refresh-cate?page_num=1&sorttype=desc&channel_id=0&tag=0&area=0&year=0&page_size=28&sort=new'
        pass

    def searchContent(self, key, quick, page="1"):
        data = self._searchContent_raw(key, quick, page)
        return self._normalize_page(data, page)

    def categoryContent(self, tid, page, filter, extend):
        data = self._categoryContent_raw(tid, page, filter, extend)
        return self._normalize_page(data, page)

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

if __name__ == '__main__':
    pass

