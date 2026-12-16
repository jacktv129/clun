# -*- coding: utf-8 -*-
import re
import sys
import json
import socket
from urllib.parse import quote, urlparse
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
	def getName(self): return "可可影视"

	def init(self, extend=""):
		self.host = "https://www.kkys20.com"
		self.image_host = "https://vres.esadj.com"
		self.headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36", "Referer": self.host + "/"}
		self.image_hosts = ["https://vres.esadj.com", "https://103.39.111.180:51050", "https://103.39.111.184:51050", "https://vres.enbymae.com", "https://vres.cyscyy.com"]
		try:
			r = self.fetch("https://vf.esadj.com/vod_pc_static_kkdy/js/rdul.js?ver=123456666", headers=self.headers, timeout=10, verify=False)
			if r is not None and getattr(r, "status_code", 0) == 200 and r.text and "vres." in r.text:
				hs = re.findall(r'"(https?://[^"]+)"', r.text or "")
				hs = [h.rstrip("/") for h in hs if "vres." in h or ":51050" in h]
				if hs:
					seen, uniq = set(), []
					for h in self.image_hosts + hs:
						if h not in seen:
							seen.add(h)
							uniq.append(h)
					self.image_hosts = uniq
					self.image_host = uniq[0]
		except Exception:
			pass
		self._img_ok = {}
		self.categories = [
			{"type_id": "1", "type_name": "电影"},
			{"type_id": "2", "type_name": "连续剧"},
			{"type_id": "3", "type_name": "动漫"},
			{"type_id": "4", "type_name": "综艺"},
			{"type_id": "6", "type_name": "短剧"},
		]
		self.filters = self._build_filters()

	def _build_filters(self):
		types = {
			"1": ["剧情", "喜剧", "动作", "爱情", "恐怖", "惊悚", "犯罪", "科幻", "悬疑", "奇幻", "冒险", "战争", "历史", "古装", "家庭", "传记", "武侠", "歌舞", "短片", "动画", "儿童", "职场"],
			"2": ["剧情", "爱情", "喜剧", "犯罪", "悬疑", "古装", "动作", "家庭", "惊悚", "奇幻", "美剧", "科幻", "历史", "战争", "韩剧", "武侠", "言情", "恐怖", "冒险", "都市", "职场"],
			"3": ["动态漫画", "剧情", "动画", "喜剧", "冒险", "动作", "奇幻", "科幻", "儿童", "搞笑", "爱情", "家庭", "短片", "热血", "益智", "悬疑", "经典", "校园", "Anime", "运动", "亲子", "青春", "恋爱", "武侠", "惊悚"],
			"4": ["纪录", "真人秀", "记录", "脱口秀", "剧情", "历史", "喜剧", "传记", "相声", "节目", "歌舞", "冒险", "运动", "Season", "犯罪", "短片", "搞笑", "晚会"],
			"6": ["王爷太子", "霸道总裁", "屌丝逆袭", "赘婿系列", "重生系列", "穿越短剧", "美女总裁", "娇妻系列", "龙王系列", "都市言情", "逆袭", "甜宠", "虐恋", "穿越", "重生", "剧情", "科幻", "武侠", "爱情", "动作", "战争", "冒险", "其它"],
		}
		areas = {
			"1": [("大陆", "中国大陆"), ("香港", "中国香港"), ("台湾", "中国台湾"), ("美国", "美国"), ("日本", "日本"), ("韩国", "韩国"), ("英国", "英国"), ("法国", "法国"), ("德国", "德国"), ("印度", "印度"), ("泰国", "泰国"), ("丹麦", "丹麦"), ("瑞典", "瑞典"), ("巴西", "巴西"), ("加拿大", "加拿大"), ("俄罗斯", "俄罗斯"), ("意大利", "意大利"), ("比利时", "比利时"), ("爱尔兰", "爱尔兰"), ("西班牙", "西班牙"), ("澳大利亚", "澳大利亚"), ("其他", "其他")],
			"2": [("大陆", "中国大陆"), ("香港", "中国香港"), ("韩国", "韩国"), ("美国", "美国"), ("日本", "日本"), ("法国", "法国"), ("英国", "英国"), ("德国", "德国"), ("台湾", "中国台湾"), ("泰国", "泰国"), ("印度", "印度"), ("其他", "其他")],
			"3": [("日本", "日本"), ("大陆", "中国大陆"), ("台湾", "中国台湾"), ("美国", "美国"), ("香港", "中国香港"), ("韩国", "韩国"), ("英国", "英国"), ("法国", "法国"), ("德国", "德国"), ("印度", "印度"), ("泰国", "泰国"), ("丹麦", "丹麦"), ("瑞典", "瑞典"), ("巴西", "巴西"), ("加拿大", "加拿大"), ("俄罗斯", "俄罗斯"), ("意大利", "意大利"), ("比利时", "比利时"), ("爱尔兰", "爱尔兰"), ("西班牙", "西班牙"), ("澳大利亚", "澳大利亚"), ("其他", "其他")],
			"4": [("大陆", "中国大陆"), ("香港", "中国香港"), ("台湾", "中国台湾"), ("美国", "美国"), ("日本", "日本"), ("韩国", "韩国"), ("其他", "其他")],
		}
		langs = ["国语", "粤语", "英语", "日语", "韩语", "法语", "其他"]
		years = [("2026", "2026"), ("2025", "2025"), ("2024", "2024"), ("2023", "2023"), ("2022", "2022"), ("2021", "2021"), ("2020", "2020"), ("10年代", "2010_2019"), ("00年代", "2000_2009"), ("90年代", "1990_1999"), ("80年代", "1980_1989"), ("更早", "0_1979")]
		sorts = {"1": [("综合", "1"), ("最新", "2"), ("最热", "3"), ("评分", "4")], "2": [("综合", "1"), ("最新", "2"), ("最热", "3"), ("评分", "4")], "3": [("综合", "1"), ("最新", "2"), ("最热", "3"), ("评分", "4")], "4": [("综合", "1"), ("最新", "2"), ("最热", "3"), ("评分", "4")], "6": [("综合", "1"), ("最新", "2"), ("最热", "3")]}
		result = {}
		for c in self.categories:
			tid = c["type_id"]
			items = [{"key": "type", "name": "类型", "value": [{"n": "全部", "v": ""}] + [{"n": t, "v": t} for t in types.get(tid, [])]}]
			if tid != "6":
				items += [
					{"key": "area", "name": "地区", "value": [{"n": "全部", "v": ""}] + [{"n": n, "v": v} for n, v in areas.get(tid, [])]},
					{"key": "lang", "name": "语言", "value": [{"n": "全部", "v": ""}] + [{"n": l, "v": l} for l in langs]},
					{"key": "year", "name": "年份", "value": [{"n": "全部", "v": ""}] + [{"n": n, "v": v} for n, v in years]},
				]
			items.append({"key": "sort", "name": "排序", "value": [{"n": n, "v": v} for n, v in sorts.get(tid, sorts["1"])]})
			result[tid] = items
		return result

	def _get(self, url):
		try:
			r = self.fetch(url, headers=self.headers, timeout=15, verify=False)
			r.encoding = "utf-8"  # 站点固定 UTF-8;apparent_encoding 探测很慢且多余
			return r.text
		except Exception:
			return None

	def _fix(self, u):
		if not u: return ""
		if u.startswith("//"): return "https:" + u
		if u.startswith("/"): return self.host + u
		return u

	def _pic(self, u):
		if not u: return ""
		u = str(u).strip()
		if not u or "logo_placeholder" in u.lower(): return ""
		if u.startswith("//"): u = "https:" + u
		if u.startswith("http"):
			try:
				host = (urlparse(u).hostname or "").lower()
				if "vres." in host or ":51050" in u:
					return self._img(u)
			except Exception:
				pass
			return u
		if u.startswith("/"):
			return self._img(self.image_host + u)
		return self._img(self.image_host + "/" + u.lstrip("/"))

	def _img_ok_host(self, host_url):
		try:
			if host_url in self._img_ok:
				return self._img_ok[host_url]
			host = urlparse(host_url).hostname or ""
			if not host:
				return False
			try:
				ips = socket.gethostbyname_ex(host)[2] or []
			except Exception:
				self._img_ok[host_url] = True
				return True
			if not ips:
				self._img_ok[host_url] = True
				return True
			ok = any(ip and not ip.startswith("127.") for ip in ips)
			self._img_ok[host_url] = ok
			return ok
		except Exception:
			return True

	def _img(self, url):
		try:
			path = urlparse(url).path or ""
			if not path:
				return url
			for h in (getattr(self, "image_hosts", None) or [getattr(self, "image_host", "")]):
				try:
					if not h:
						continue
					if not self._img_ok_host(h):
						continue
					return h.rstrip("/") + path
				except Exception:
					continue
			return url
		except Exception:
			return url

	def _html(self, content):
		# Chaquopy(UCS-4)下 etree.HTML(str) 遇数学字母等增补平面字符会报
		# "encoding not supported USC4 little endian",统一走 bytes 路径
		if not content: return None
		return etree.HTML(content.encode('utf-8'))

	def _playable(self, url):
		# 播放页是否内嵌可直接播放的 m3u8/mp4(否则为 APP 专属线路)。
		# 光有 URL 不够——部分 CDN(如 vip.ffzy-plays.com)会 403,需带播放器同款 headers 实测出流
		h = self._get(url)
		if not h: return False
		m = re.search(r'playSource\s*=\s*\{[^}]*?src:\s*"([^"]+)"', h) or \
			re.search(r'https?://[^\s"\'<>]+\.(?:m3u8|mp4|flv|mkv|webm)[^\s"\'<>]*', h)
		if not m: return False
		u = self._fix(m.group(1))
		header = {"User-Agent": self.headers["User-Agent"], "Referer": self._referer(u)}
		try:
			r = self.fetch(u, headers=header, timeout=8, verify=False, stream=True)
			head = r.raw.read(16).decode('utf-8', 'ignore').lstrip().lower()
			r.close()
			return r.status_code == 200 and bool(head) and not head.startswith('<')
		except Exception:
			return False

	def _referer(self, url):
		# 统一使用站点标准 host 作为 Referer:
		# 实测该 CDN 对 m3u8/ts 均接受 host 根地址;精确 m3u8 地址反而
		# 在部分线路(ts 分片)触发防盗链返回 3 字节 "OK\n"
		return self.host + "/"

	def _play_lines(self, tree):
		# 详情页“切换线路”与“选集播放”通过索引一一对应,这里成对提取。
		sources = []
		for a in tree.xpath('//div[contains(@class,"source-list-box-main")]//a[contains(@class,"source-item")]'):
			name = "".join(a.xpath('.//span[contains(@class,"source-item-label")]//text()')).strip()
			if name:
				sources.append(name)
		lines = []
		for li in tree.xpath('//div[contains(@class,"episode-list-box-main")]/div[contains(@class,"episode-list")]'):
			eps = [f'{"".join(a.xpath(".//text()")).strip() or "播放"}${self._fix(a.get("href", ""))}' for a in li.xpath('.//a[contains(@href,"/play/")]')]
			if eps:
				lines.append(eps)
		if not lines:
			return []
		if not sources:
			sources = [f"线路{i + 1}" for i in range(len(lines))]
		while len(lines) > len(sources):
			sources.append(f"线路{len(sources) + 1}")
		pairs = list(zip(sources[:len(lines)], lines))
		return [(name, eps) for name, eps in pairs if "4k" not in name.lower()]

	def _parse_list(self, html):
		if not html: return []
		tree = self._html(html)
		if tree is None: return []
		out, seen = [], set()
		for a in tree.xpath('//div[contains(@class,"module-item")]//a[contains(@class,"v-item")]'):
			href = a.get("href", "")
			m = re.search(r'/detail/(\d+)\.html', href)
			if not m or m.group(1) in seen: continue
			seen.add(m.group(1))
			name = "".join(a.xpath('.//div[contains(@class,"v-item-title")][not(@style)]//text()')).strip()
			if not name: continue
			pic = (a.xpath('.//img[not(contains(@data-original,"logo_placeholder"))]/@data-original') or [""])[0]
			rem = "".join(a.xpath('.//div[contains(@class,"v-item-bottom")]//text()')).strip()
			out.append({"vod_id": m.group(1), "vod_name": name, "vod_pic": self._pic(pic), "vod_remarks": rem})
		return out

	def homeContent(self, filter):
		return {"class": self.categories, "list": self._parse_list(self._get(self.host + "/")), "filters": self.filters}

	def homeVideoContent(self):
		return {"list": self._parse_list(self._get(self.host + "/"))}

	def categoryContent(self, tid, pg, filter, extend):
		extend = extend or {}
		typ = quote(str(extend.get("type", "")))
		area = quote(str(extend.get("area", "")))
		lang = quote(str(extend.get("lang", "")))
		year = quote(str(extend.get("year", "")))
		sort = str(extend.get("sort", "3") or "3")
		try:
			page = int(pg or 1)
		except (TypeError, ValueError):
			page = 1
		html = self._get(f"{self.host}/show/{tid}-{typ}-{area}-{lang}-{year}-{sort}-{page}.html")
		items = self._parse_list(html)
		pagecount = page + 1 if html and "page-item-next" in html else page
		return {"page": page, "pagecount": pagecount, "limit": len(items), "total": len(items), "list": items}

	def _names(self, txt):
		txt = re.sub(r'\s*/\s*', '/', txt)
		return re.sub(r'\s+', ' ', txt).strip(' /')

	def detailContent(self, ids):
		vid = ids[0]
		html = self._get(f"{self.host}/detail/{vid}.html")
		result = {"list": []}
		if not html: return result
		tree = self._html(html)
		if tree is None: return result
		# 站点用 CSS 隐藏奇数位 strong(水印),可见标题为偶数位;无水印时退化为 strong[1]
		name = "".join(tree.xpath('//div[contains(@class,"detail-title")]//strong[position() mod 2 = 0]/text()')).strip()
		if not name: name = "".join(tree.xpath('//div[contains(@class,"detail-title")]//strong[1]/text()')).strip()
		pic = (tree.xpath('//div[contains(@class,"detail-pic")]//img[not(contains(@data-original,"logo_placeholder"))]/@data-original') or [""])[0]
		desc = "".join(tree.xpath('//div[contains(@class,"detail-desc")]//text()')).strip()
		vod = {"vod_id": vid, "vod_name": name, "vod_pic": self._pic(pic), "vod_content": desc}
		rows = {}
		for r in tree.xpath('//div[contains(@class,"detail-info-row")]'):
			k = "".join(r.xpath('.//*[contains(@class,"detail-info-row-side")]//text()')).strip().rstrip(":")
			v = "".join(r.xpath('.//*[contains(@class,"detail-info-row-main")]//text()')).strip()
			if k and v: rows[k] = v
		if "导演" in rows: vod["vod_director"] = self._names(rows["导演"])
		if "演员" in rows: vod["vod_actor"] = self._names(rows["演员"])
		if "首映" in rows:
			ym = re.search(r'(19|20)\d{2}', rows["首映"])
			if ym: vod["vod_year"] = ym.group(0)
		if "备注" in rows: vod["vod_remarks"] = rows["备注"]
		# detail-tags 形如 [年份, 地区, 类型...]
		tags = ["".join(a.xpath('.//text()')).strip() for a in tree.xpath('//a[contains(@class,"detail-tags-item")]')]
		tags = [t for t in tags if t]
		if tags:
			ym = re.search(r'(19|20)\d{2}', tags[0])
			if "vod_year" not in vod and ym: vod["vod_year"] = ym.group(0)
			if len(tags) > 1: vod["vod_area"] = tags[1]
			if len(tags) > 2: vod["vod_type"] = "/".join(tags[2:])
		lines = self._play_lines(tree)
		if not lines: return result
		# 只探测少量线路的首集;非直连线路仍保留给 App 手动切换,不放过多网络请求。
		if not self._playable(lines[0][1][0].split('$', 1)[1]):
			for i in range(1, min(len(lines), 8)):
				if self._playable(lines[i][1][0].split('$', 1)[1]):
					lines.insert(0, lines.pop(i))
					break
		vod["vod_play_from"] = "$$$".join(name for name, _ in lines)
		vod["vod_play_url"] = "$$$".join("#".join(eps) for _, eps in lines)
		result["list"].append(vod)
		return result

	def searchContent(self, key, quick, pg="1"):
		k = quote(key)
		items = []
		h = self._get(f"{self.host}/search?k={k}")
		m = re.search(r'name="t"\s+value="([^"]+)"', h or "")
		if m:
			url = f"{self.host}/search?k={k}&t={quote(m.group(1))}"
			if pg and pg != "1": url += f"&page={pg}"
			h2 = self._get(url)
			if h2:
				tree = self._html(h2)
				if tree is not None:
					for a in tree.xpath('//a[contains(@class,"search-result-item")]'):
						m2 = re.search(r'/detail/(\d+)\.html', a.get("href", ""))
						if not m2: continue
						name = "".join(a.xpath('.//*[contains(@class,"title")]//text()')).strip()
						if not name: continue
						pic = (a.xpath('.//img[not(contains(@data-original,"logo_placeholder"))]/@data-original') or [""])[0]
						items.append({"vod_id": m2.group(1), "vod_name": name, "vod_pic": self._pic(pic)})
		return {"list": items, "page": int(pg or 1)}

	def playerContent(self, flag, id, vipFlags):
		url = self._fix(id)
		play = ""
		html = self._get(url)
		if html:
			for pat in [r'playSource\s*=\s*\{[^}]*?src:\s*"([^"]+)"',
						r'(https?://[^\s"\'<>]+\.m3u8[^\s"\'<>]*)',
						r'(https?://[^\s"\'<>]+\.(?:mp4|flv|mkv|webm)[^\s"\'<>]*)']:
				m = re.search(pat, html)
				if m:
					play = m.group(1)
					break
		play = self._fix(play)
		if not play:
			return {"parse": 1, "url": url, "header": json.dumps(self.headers)}
		header = {"User-Agent": self.headers["User-Agent"]}
		header["Referer"] = self._referer(play)
		return {"parse": 0, "url": play, "header": json.dumps(header)}

	def isVideoFormat(self, url): return ".m3u8" in url or ".mp4" in url

	def manualVideoCheck(self): return False

	def localProxy(self, param): return None

	def destroy(self): return None
