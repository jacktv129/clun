# -*- coding: utf-8 -*-
# by @嗷呜
import concurrent.futures
import json
import re
import sys
import time
from base64 import b64decode, b64encode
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
    from pyquery import PyQuery as pq
except Exception:
    pq = _PyQuery
sys.path.append('..')
from base.spider import Spider


class Spider(Spider):

    def init(self, extend=""):
        try:
            self.host = self.gethost() or 'https://www.nmdvd.com'
        except Exception:
            self.host = 'https://www.nmdvd.com'
        pass

    def getName(self):
        pass

    def isVideoFormat(self, url):
        pass

    def manualVideoCheck(self):
        pass

    def destroy(self):
        pass

    headers = {
        'User-Agent': 'Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36',
        'Pragma': 'no-cache',
        'Cache-Control': 'no-cache',
        'sec-ch-ua-platform': '"Android"',
        'sec-ch-ua': '"Not/A)Brand";v="8", "Chromium";v="130", "Google Chrome";v="130"',
        'DNT': '1',
        'sec-ch-ua-mobile': '?1',
        'Sec-Fetch-Site': 'cross-site',
        'Sec-Fetch-Mode': 'no-cors',
        'Sec-Fetch-Dest': 'video',
        'Sec-Fetch-Storage-Access': 'active',
        'Accept-Language': 'zh-CN,zh;q=0.9,en;q=0.8'
    }

    config ={"1": [{"key": "cateId","name": "类型","value": [{"n": "全部","v": "1"},{"n": "动作片","v": "5"},{"n": "喜剧片","v": "6"},{"n": "爱情片","v": "7"},{"n": "科幻片","v": "8"},{"n": "恐怖片","v": "9"},{"n": "剧情片","v": "10"},{"n": "战争片","v": "11"},{"n": "惊悚片","v": "16"},{"n": "奇幻片","v": "17"}]},{"key": "area","name": "地区","value": [{"n": "全部","v": ""},{"n": "大陆","v": "大陆"},{"n": "香港","v": "香港"},{"n": "台湾","v": "台湾"},{"n": "美国","v": "美国"},{"n": "韩国","v": "韩国"},{"n": "日本","v": "日本"},{"n": "泰国","v": "泰国"},{"n": "新加坡","v": "新加坡"},{"n": "马来西亚","v": "马来西亚"},{"n": "印度","v": "印度"},{"n": "英国","v": "英国"},{"n": "法国","v": "法国"},{"n": "加拿大","v": "加拿大"},{"n": "西班牙","v": "西班牙"},{"n": "俄罗斯","v": "俄罗斯"},{"n": "其它","v": "其它"}]},{"key": "year","name": "时间","value": [{"n": "全部","v": ""},{"n": "2024","v": "2024"},{"n": "2023","v": "2023"},{"n": "2022","v": "2022"},{"n": "2021","v": "2021"},{"n": "2020","v": "2020"},{"n": "2019","v": "2019"},{"n": "2018","v": "2018"},{"n": "2017","v": "2017"},{"n": "2016","v": "2016"},{"n": "2015","v": "2015"},{"n": "2014","v": "2014"},{"n": "2013","v": "2013"},{"n": "2012","v": "2012"},{"n": "2011","v": "2011"},{"n": "2010","v": "2010"},{"n": "2009","v": "2009"},{"n": "2008","v": "2008"},{"n": "2007","v": "2007"},{"n": "2006","v": "2006"},{"n": "2005","v": "2005"},{"n": "2004","v": "2004"},{"n": "2003","v": "2003"},{"n": "2002","v": "2002"},{"n": "2001","v": "2001"},{"n": "2000","v": "2000"},{"n": "1999","v": "1999"},{"n": "1998","v": "1998"},{"n": "1997","v": "1997"},{"n": "1996","v": "1996"},{"n": "1995","v": "1995"},{"n": "1994","v": "1994"},{"n": "1993","v": "1993"},{"n": "1992","v": "1992"},{"n": "1991","v": "1991"},{"n": "1990","v": "1990"},{"n": "1989","v": "1989"},{"n": "1988","v": "1988"},{"n": "1987","v": "1987"},{"n": "1986","v": "1986"},{"n": "1985","v": "1985"},{"n": "1984","v": "1984"},{"n": "1983","v": "1983"},{"n": "1982","v": "1982"},{"n": "1981","v": "1981"},{"n": "1980","v": "1980"},{"n": "1979","v": "1979"},{"n": "1978","v": "1978"},{"n": "1977","v": "1977"},{"n": "1976","v": "1976"},{"n": "1975","v": "1975"},{"n": "1974","v": "1974"},{"n": "1973","v": "1973"},{"n": "1972","v": "1972"},{"n": "1971","v": "1971"},{"n": "1970","v": "1970"},{"n": "1969","v": "1969"},{"n": "1968","v": "1968"},{"n": "1967","v": "1967"},{"n": "1966","v": "1966"},{"n": "1965","v": "1965"},{"n": "1964","v": "1964"},{"n": "1963","v": "1963"},{"n": "1962","v": "1962"},{"n": "1961","v": "1961"},{"n": "1960","v": "1960"},{"n": "1959","v": "1959"},{"n": "1958","v": "1958"},{"n": "1957","v": "1957"},{"n": "1956","v": "1956"},{"n": "1955","v": "1955"},{"n": "1954","v": "1954"},{"n": "1953","v": "1953"},{"n": "1952","v": "1952"},{"n": "1951","v": "1951"},{"n": "1950","v": "1950"},{"n": "1949","v": "1949"},{"n": "1948","v": "1948"},{"n": "1947","v": "1947"},{"n": "1946","v": "1946"},{"n": "1945","v": "1945"},{"n": "1944","v": "1944"},{"n": "1943","v": "1943"},{"n": "1942","v": "1942"},{"n": "1941","v": "1941"},{"n": "1940","v": "1940"},{"n": "1939","v": "1939"},{"n": "1938","v": "1938"},{"n": "1937","v": "1937"},{"n": "1936","v": "1936"},{"n": "1935","v": "1935"},{"n": "1934","v": "1934"},{"n": "1933","v": "1933"},{"n": "1932","v": "1932"},{"n": "1931","v": "1931"},{"n": "1930","v": "1930"},{"n": "1929","v": "1929"},{"n": "1928","v": "1928"},{"n": "1927","v": "1927"},{"n": "1926","v": "1926"},{"n": "1925","v": "1925"},{"n": "1924","v": "1924"},{"n": "1923","v": "1923"},{"n": "1922","v": "1922"},{"n": "1921","v": "1921"},{"n": "1920","v": "1920"},{"n": "1919","v": "1919"},{"n": "1918","v": "1918"},{"n": "1917","v": "1917"},{"n": "1916","v": "1916"},{"n": "1915","v": "1915"},{"n": "1914","v": "1914"}]},{"key": "letter","name": "字母","value": [{"n": "全部","v": ""},{"n": "A","v": "A"},{"n": "B","v": "B"},{"n": "C","v": "C"},{"n": "D","v": "D"},{"n": "E","v": "E"},{"n": "F","v": "F"},{"n": "G","v": "G"},{"n": "H","v": "H"},{"n": "I","v": "I"},{"n": "J","v": "J"},{"n": "K","v": "K"},{"n": "L","v": "L"},{"n": "M","v": "M"},{"n": "N","v": "N"},{"n": "O","v": "O"},{"n": "P","v": "P"},{"n": "Q","v": "Q"},{"n": "R","v": "R"},{"n": "S","v": "S"},{"n": "T","v": "T"},{"n": "U","v": "U"},{"n": "V","v": "V"},{"n": "W","v": "W"},{"n": "X","v": "X"},{"n": "Y","v": "Y"},{"n": "Z","v": "Z"},{"n": "0-9","v": "0-9"}]},{"key": "by","name": "排序","value": [{"n": "全部","v": ""},{"n": "时间","v": "time"},{"n": "人气","v": "hits"},{"n": "评分","v": "score"}]}],"2": [{"key": "cateId","name": "类型","value": [{"n": "全部","v": "2"},{"n": "国产剧","v": "12"},{"n": "港台泰","v": "13"},{"n": "日韩剧","v": "14"},{"n": "欧美剧","v": "15"}]},{"key": "area","name": "地区","value": [{"n": "全部","v": ""},{"n": "大陆","v": "大陆"},{"n": "香港","v": "香港"},{"n": "台湾","v": "台湾"},{"n": "美国","v": "美国"},{"n": "韩国","v": "韩国"},{"n": "日本","v": "日本"},{"n": "泰国","v": "泰国"},{"n": "新加坡","v": "新加坡"},{"n": "马来西亚","v": "马来西亚"},{"n": "印度","v": "印度"},{"n": "英国","v": "英国"},{"n": "法国","v": "法国"},{"n": "加拿大","v": "加拿大"},{"n": "西班牙","v": "西班牙"},{"n": "俄罗斯","v": "俄罗斯"},{"n": "其它","v": "其它"}]},{"key": "year","name": "时间","value": [{"n": "全部","v": ""},{"n": "2024","v": "2024"},{"n": "2023","v": "2023"},{"n": "2022","v": "2022"},{"n": "2021","v": "2021"},{"n": "2020","v": "2020"},{"n": "2019","v": "2019"},{"n": "2018","v": "2018"},{"n": "2017","v": "2017"},{"n": "2016","v": "2016"},{"n": "2015","v": "2015"},{"n": "2014","v": "2014"},{"n": "2013","v": "2013"},{"n": "2012","v": "2012"},{"n": "2011","v": "2011"},{"n": "2010","v": "2010"},{"n": "2009","v": "2009"},{"n": "2008","v": "2008"},{"n": "2007","v": "2007"},{"n": "2006","v": "2006"},{"n": "2005","v": "2005"},{"n": "2004","v": "2004"},{"n": "2003","v": "2003"},{"n": "2002","v": "2002"},{"n": "2001","v": "2001"},{"n": "2000","v": "2000"},{"n": "1999","v": "1999"},{"n": "1998","v": "1998"},{"n": "1997","v": "1997"},{"n": "1996","v": "1996"},{"n": "1995","v": "1995"},{"n": "1994","v": "1994"},{"n": "1993","v": "1993"},{"n": "1992","v": "1992"},{"n": "1991","v": "1991"},{"n": "1990","v": "1990"},{"n": "1989","v": "1989"},{"n": "1988","v": "1988"},{"n": "1987","v": "1987"},{"n": "1986","v": "1986"},{"n": "1985","v": "1985"},{"n": "1984","v": "1984"},{"n": "1983","v": "1983"},{"n": "1982","v": "1982"},{"n": "1981","v": "1981"},{"n": "1980","v": "1980"},{"n": "1979","v": "1979"},{"n": "1978","v": "1978"},{"n": "1977","v": "1977"},{"n": "1976","v": "1976"},{"n": "1975","v": "1975"},{"n": "1974","v": "1974"},{"n": "1973","v": "1973"},{"n": "1972","v": "1972"},{"n": "1971","v": "1971"},{"n": "1970","v": "1970"},{"n": "1969","v": "1969"},{"n": "1968","v": "1968"},{"n": "1967","v": "1967"},{"n": "1966","v": "1966"},{"n": "1965","v": "1965"},{"n": "1964","v": "1964"},{"n": "1963","v": "1963"},{"n": "1962","v": "1962"},{"n": "1961","v": "1961"},{"n": "1960","v": "1960"}]},{"key": "letter","name": "字母","value": [{"n": "全部","v": ""},{"n": "A","v": "A"},{"n": "B","v": "B"},{"n": "C","v": "C"},{"n": "D","v": "D"},{"n": "E","v": "E"},{"n": "F","v": "F"},{"n": "G","v": "G"},{"n": "H","v": "H"},{"n": "I","v": "I"},{"n": "J","v": "J"},{"n": "K","v": "K"},{"n": "L","v": "L"},{"n": "M","v": "M"},{"n": "N","v": "N"},{"n": "O","v": "O"},{"n": "P","v": "P"},{"n": "Q","v": "Q"},{"n": "R","v": "R"},{"n": "S","v": "S"},{"n": "T","v": "T"},{"n": "U","v": "U"},{"n": "V","v": "V"},{"n": "W","v": "W"},{"n": "X","v": "X"},{"n": "Y","v": "Y"},{"n": "Z","v": "Z"},{"n": "0-9","v": "0-9"}]},{"key": "by","name": "排序","value": [{"n": "全部","v": ""},{"n": "时间","v": "time"},{"n": "人气","v": "hits"},{"n": "评分","v": "score"}]}],"3": [{"key": "area","name": "地区","value": [{"n": "全部","v": ""},{"n": "大陆","v": "大陆"},{"n": "香港","v": "香港"},{"n": "台湾","v": "台湾"},{"n": "美国","v": "美国"},{"n": "韩国","v": "韩国"},{"n": "日本","v": "日本"},{"n": "泰国","v": "泰国"},{"n": "新加坡","v": "新加坡"},{"n": "马来西亚","v": "马来西亚"},{"n": "印度","v": "印度"},{"n": "英国","v": "英国"},{"n": "法国","v": "法国"},{"n": "加拿大","v": "加拿大"},{"n": "西班牙","v": "西班牙"},{"n": "俄罗斯","v": "俄罗斯"},{"n": "其它","v": "其它"}]},{"key": "year","name": "时间","value": [{"n": "全部","v": ""},{"n": "2024","v": "2024"},{"n": "2023","v": "2023"},{"n": "2022","v": "2022"},{"n": "2021","v": "2021"},{"n": "2020","v": "2020"},{"n": "2019","v": "2019"},{"n": "2018","v": "2018"},{"n": "2017","v": "2017"},{"n": "2016","v": "2016"},{"n": "2015","v": "2015"},{"n": "2014","v": "2014"},{"n": "2013","v": "2013"},{"n": "2012","v": "2012"},{"n": "2011","v": "2011"},{"n": "2010","v": "2010"},{"n": "2009","v": "2009"},{"n": "2008","v": "2008"},{"n": "2007","v": "2007"},{"n": "2006","v": "2006"},{"n": "2005","v": "2005"},{"n": "2004","v": "2004"},{"n": "2003","v": "2003"},{"n": "2002","v": "2002"},{"n": "2001","v": "2001"},{"n": "2000","v": "2000"},{"n": "1999","v": "1999"},{"n": "1998","v": "1998"},{"n": "1997","v": "1997"},{"n": "1996","v": "1996"},{"n": "1995","v": "1995"},{"n": "1994","v": "1994"},{"n": "1993","v": "1993"},{"n": "1992","v": "1992"},{"n": "1991","v": "1991"},{"n": "1990","v": "1990"},{"n": "1989","v": "1989"},{"n": "1988","v": "1988"},{"n": "1987","v": "1987"},{"n": "1986","v": "1986"},{"n": "1985","v": "1985"},{"n": "1984","v": "1984"},{"n": "1983","v": "1983"}]},{"key": "letter","name": "字母","value": [{"n": "全部","v": ""},{"n": "A","v": "A"},{"n": "B","v": "B"},{"n": "C","v": "C"},{"n": "D","v": "D"},{"n": "E","v": "E"},{"n": "F","v": "F"},{"n": "G","v": "G"},{"n": "H","v": "H"},{"n": "I","v": "I"},{"n": "J","v": "J"},{"n": "K","v": "K"},{"n": "L","v": "L"},{"n": "M","v": "M"},{"n": "N","v": "N"},{"n": "O","v": "O"},{"n": "P","v": "P"},{"n": "Q","v": "Q"},{"n": "R","v": "R"},{"n": "S","v": "S"},{"n": "T","v": "T"},{"n": "U","v": "U"},{"n": "V","v": "V"},{"n": "W","v": "W"},{"n": "X","v": "X"},{"n": "Y","v": "Y"},{"n": "Z","v": "Z"},{"n": "0-9","v": "0-9"}]},{"key": "by","name": "排序","value": [{"n": "全部","v": ""},{"n": "时间","v": "time"},{"n": "人气","v": "hits"},{"n": "评分","v": "score"}]}],"4": [{"key": "cateId","name": "类型","value": [{"n": "全部","v": "4"},{"n": "动漫剧","v": "18"},{"n": "动漫片","v": "19"}]},{"key": "area","name": "地区","value": [{"n": "全部","v": ""},{"n": "大陆","v": "大陆"},{"n": "香港","v": "香港"},{"n": "台湾","v": "台湾"},{"n": "美国","v": "美国"},{"n": "韩国","v": "韩国"},{"n": "日本","v": "日本"},{"n": "泰国","v": "泰国"},{"n": "新加坡","v": "新加坡"},{"n": "马来西亚","v": "马来西亚"},{"n": "印度","v": "印度"},{"n": "英国","v": "英国"},{"n": "法国","v": "法国"},{"n": "加拿大","v": "加拿大"},{"n": "西班牙","v": "西班牙"},{"n": "俄罗斯","v": "俄罗斯"},{"n": "其它","v": "其它"}]},{"key": "year","name": "时间","value": [{"n": "全部","v": ""},{"n": "2024","v": "2024"},{"n": "2023","v": "2023"},{"n": "2022","v": "2022"},{"n": "2021","v": "2021"},{"n": "2020","v": "2020"},{"n": "2019","v": "2019"},{"n": "2018","v": "2018"},{"n": "2017","v": "2017"},{"n": "2016","v": "2016"},{"n": "2015","v": "2015"},{"n": "2014","v": "2014"},{"n": "2013","v": "2013"},{"n": "2012","v": "2012"},{"n": "2011","v": "2011"},{"n": "2010","v": "2010"},{"n": "2009","v": "2009"},{"n": "2008","v": "2008"},{"n": "2007","v": "2007"},{"n": "2006","v": "2006"},{"n": "2005","v": "2005"},{"n": "2004","v": "2004"},{"n": "2003","v": "2003"},{"n": "2002","v": "2002"},{"n": "2001","v": "2001"},{"n": "2000","v": "2000"},{"n": "1999","v": "1999"},{"n": "1998","v": "1998"},{"n": "1997","v": "1997"},{"n": "1996","v": "1996"},{"n": "1995","v": "1995"},{"n": "1994","v": "1994"},{"n": "1993","v": "1993"},{"n": "1992","v": "1992"},{"n": "1991","v": "1991"},{"n": "1990","v": "1990"},{"n": "1989","v": "1989"},{"n": "1988","v": "1988"},{"n": "1987","v": "1987"},{"n": "1986","v": "1986"},{"n": "1985","v": "1985"},{"n": "1984","v": "1984"},{"n": "1983","v": "1983"},{"n": "1982","v": "1982"},{"n": "1981","v": "1981"},{"n": "1980","v": "1980"},{"n": "1979","v": "1979"},{"n": "1978","v": "1978"},{"n": "1977","v": "1977"},{"n": "1976","v": "1976"},{"n": "1975","v": "1975"},{"n": "1974","v": "1974"},{"n": "1973","v": "1973"},{"n": "1972","v": "1972"},{"n": "1971","v": "1971"},{"n": "1970","v": "1970"},{"n": "1969","v": "1969"},{"n": "1968","v": "1968"},{"n": "1967","v": "1967"}]},{"key": "letter","name": "字母","value": [{"n": "全部","v": ""},{"n": "A","v": "A"},{"n": "B","v": "B"},{"n": "C","v": "C"},{"n": "D","v": "D"},{"n": "E","v": "E"},{"n": "F","v": "F"},{"n": "G","v": "G"},{"n": "H","v": "H"},{"n": "I","v": "I"},{"n": "J","v": "J"},{"n": "K","v": "K"},{"n": "L","v": "L"},{"n": "M","v": "M"},{"n": "N","v": "N"},{"n": "O","v": "O"},{"n": "P","v": "P"},{"n": "Q","v": "Q"},{"n": "R","v": "R"},{"n": "S","v": "S"},{"n": "T","v": "T"},{"n": "U","v": "U"},{"n": "V","v": "V"},{"n": "W","v": "W"},{"n": "X","v": "X"},{"n": "Y","v": "Y"},{"n": "Z","v": "Z"},{"n": "0-9","v": "0-9"}]},{"key": "by","name": "排序","value": [{"n": "全部","v": ""},{"n": "时间","v": "time"},{"n": "人气","v": "hits"},{"n": "评分","v": "score"}]}],"26": [{"key": "area","name": "地区","value": [{"n": "全部","v": ""},{"n": "大陆","v": "大陆"},{"n": "香港","v": "香港"},{"n": "台湾","v": "台湾"},{"n": "美国","v": "美国"},{"n": "韩国","v": "韩国"},{"n": "日本","v": "日本"},{"n": "泰国","v": "泰国"},{"n": "新加坡","v": "新加坡"},{"n": "马来西亚","v": "马来西亚"},{"n": "印度","v": "印度"},{"n": "英国","v": "英国"},{"n": "法国","v": "法国"},{"n": "加拿大","v": "加拿大"},{"n": "西班牙","v": "西班牙"},{"n": "俄罗斯","v": "俄罗斯"},{"n": "其它","v": "其它"}]},{"key": "year","name": "时间","value": [{"n": "全部","v": ""},{"n": "2024","v": "2024"},{"n": "2023","v": "2023"},{"n": "2022","v": "2022"},{"n": "2021","v": "2021"},{"n": "2020","v": "2020"}]},{"key": "letter","name": "字母","value": [{"n": "全部","v": ""},{"n": "A","v": "A"},{"n": "B","v": "B"},{"n": "C","v": "C"},{"n": "D","v": "D"},{"n": "E","v": "E"},{"n": "F","v": "F"},{"n": "G","v": "G"},{"n": "H","v": "H"},{"n": "I","v": "I"},{"n": "J","v": "J"},{"n": "K","v": "K"},{"n": "L","v": "L"},{"n": "M","v": "M"},{"n": "N","v": "N"},{"n": "O","v": "O"},{"n": "P","v": "P"},{"n": "Q","v": "Q"},{"n": "R","v": "R"},{"n": "S","v": "S"},{"n": "T","v": "T"},{"n": "U","v": "U"},{"n": "V","v": "V"},{"n": "W","v": "W"},{"n": "X","v": "X"},{"n": "Y","v": "Y"},{"n": "Z","v": "Z"},{"n": "0-9","v": "0-9"}]},{"key": "by","name": "排序","value": [{"n": "全部","v": ""},{"n": "时间","v": "time"},{"n": "人气","v": "hits"},{"n": "评分","v": "score"}]}]}

    def homeContent(self, filter):
        data = self.getpq()
        cdata = data('#topnav .swiper-wrapper li')
        result = {}
        classes = []
        videos = []
        for k in cdata.items():
            i = k('a').attr('href')
            if i and 'type' in i and '音乐' not in k.text():
                classes.append({
                    'type_name': k.text(),
                    'type_id': i.split('-')[-3],
                })
        for i in list(data('.globalPicList').items())[1:]:
            videos.extend(self.getlist(i('ul li')))
        result['class'] = classes
        result['filters'] = self.config
        result['list'] = videos
        return result

    def homeVideoContent(self):
        pass

    def categoryContent(self, tid, pg, filter, extend):
        data = self.getpq(
            f"/vod-list-id-{extend.get('cateId', tid)}-pg-{pg}-order--by-{extend.get('by', 'time')}-class-0-year-{extend.get('year', '')}-letter-{extend.get('letter', '')}-area-{extend.get('area', '')}-lang-.html")
        result = {}
        result['list'] = self.getlist(data('.globalPicList .resize_list li'))
        result['page'] = pg
        result['pagecount'] = 9999
        result['limit'] = 90
        result['total'] = 999999
        return result

    def detailContent(self, ids):
        data = self.getpq(ids[0])
        v = data('.numList ul li').eq(0)('a').attr('href')
        html = self.getpq(v)
        d = html('.detailPosterIntro script').eq(0).text()
        mac_from = re.search(r"mac_from='(.*?)'", d)
        mac_url = re.search(r"mac_url='(.*?)'", d).group(1)
        z = data('.page-bd')
        c = z('.desc_item')
        vod = {
            'vod_name': z('h1 a').text(),
            'vod_year': c.eq(3)('a').text(),
            'vod_remarks': c.eq(0)('font').text(),
            'vod_actor': c.eq(1)('a').text(),
            'vod_director': c.eq(2)('a').text(),
            'vod_content': data('.detail-con p').text().split('：')[-1],
            'vod_play_from': mac_from.group(1) if mac_from else '呜呜呜',
            'vod_play_url': mac_url
        }
        return {'list': [vod]}

    def searchContent(self, key, quick, pg="1"):
        data = pq(self.post(f"{self.host}/index.php?m=vod-search", data={'wd': key}, headers=self.headers).text)
        video = []
        for k in data('#data_list li').items():
            video.append({
                'vod_id': k('.pic a').attr('href'),
                'vod_name': k('.sTit').text(),
                'vod_pic': k('.pic img').attr('src'),
                'vod_year': k('.sStyle').text(),
                'vod_remarks': k('.sDes').eq(-1).text()
            })
        return {'list': video, 'page': pg}

    def playerContent(self, flag, id, vipFlags):
        try:
            if flag == '呜呜呜': raise Exception('未找到播放地址')
            jxdata = self.getpq(f"/player/{flag}.js").html()
            jxurl = re.search(r'http.*?url=', jxdata).group()
            data = self.fetch(f"{jxurl}{id}", headers=self.headers).text
            matches = re.findall(r'http.*?url=', data)
            if len(matches):
                url = []
                for i, x in enumerate(matches):
                    js = {'jx': x, 'id': id}
                    purl = f"{self.getProxyUrl()}&wdict={self.e64(json.dumps(js))}"
                    url.extend([f'线路{i + 1}', purl])
            else:
                url = re.search(r"url='(.*?)'", data).group(1)
            if not url: raise Exception('未找到播放地址')
            p = 0
        except:
            p, url = 1, id
        return {'parse': p, 'url': url, 'header': self.headers}

    def localProxy(self, param):
        wdict = json.loads(self.d64(param['wdict']))
        url = f"{wdict['jx']}{wdict['id']}"
        data = pq(self.fetch(url, headers=self.headers).text)
        html = data('script').eq(-1).text()
        url = re.search(r'src="(.*?)"', html).group(1)
        return [302, 'text/html', None, {'Location': url}]

    def liveContent(self, url):
        pass

    def gethost(self):
        data = pq(self.fetch('https://www.nmdvd.com', headers=self.headers).text)
        hlist = data('a[rel="nofollow"] b').text().split(' ')
        return self.host_late(hlist)

    def host_late(self, urls):
        with concurrent.futures.ThreadPoolExecutor() as executor:
            future_to_url = {
                executor.submit(self.test_host, f"https://{url}"): f"https://{url}"
                for url in urls
            }
            results = {}
            for future in concurrent.futures.as_completed(future_to_url):
                url = future_to_url[future]
                try:
                    results[url] = future.result()
                except Exception as e:
                    results[url] = float('inf')
        min_url = min(results.items(), key=lambda x: x[1])[0] if results else None
        if all(delay == float('inf') for delay in results.values()) or not min_url:
            return f"https://{urls[0]}"
        return min_url

    def test_host(self, url):
        try:
            start_time = time.monotonic()
            response = requests.head(
                url,
                timeout=1.0,
                allow_redirects=False,
                headers=self.headers
            )
            response.raise_for_status()
            return (time.monotonic() - start_time) * 1000
        except Exception as e:
            print(f"测试{url}失败: {str(e)}")
            return float('inf')

    def getpq(self, path=''):
        data = self.fetch(f"{self.host}{path}", headers=self.headers).text
        return pq(data)

    def getlist(self, data):
        videos = []
        for k in data.items():
            i = k('.sBottom')
            j = i('em').text()
            i.remove('em')
            videos.append({
                'vod_id': k('a').attr('href'),
                'vod_name': k('.sTit').text(),
                'vod_pic': k('.pic img').attr('src'),
                'vod_year': j,
                'vod_remarks': i.text(),
            })
        return videos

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
