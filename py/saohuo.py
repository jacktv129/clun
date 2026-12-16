# -*- coding: utf-8 -*-
import re, json, time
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
from base.spider import Spider

class Spider(Spider):
	def getName(self): return "骚火电影"
# 最新备用域名：https://shdy2.com，请及时收藏网址发布页 http://shapp.us
	def init(self, extend=""):
		self.host = "https://shdy5.us"
		self.headers = {"User-Agent": "Mozilla/5.0", "Accept-Language": "zh-CN,zh;q=0.9", "Referer": "https://www.baidu.com/"}
		self.categories = [
			{"type_id": "1", "type_name": "电影"},
			{"type_id": "10", "type_name": "科幻"},
			{"type_id": "11", "type_name": "战争"},
			{"type_id": "12", "type_name": "犯罪"},
			{"type_id": "13", "type_name": "动画"},
			{"type_id": "14", "type_name": "奇幻"},
			{"type_id": "15", "type_name": "剧情"},
			{"type_id": "16", "type_name": "冒险"},
			{"type_id": "17", "type_name": "悬疑"},
			{"type_id": "18", "type_name": "惊悚"},
			{"type_id": "19", "type_name": "其它"},
			{"type_id": "2", "type_name": "电视剧"},
			{"type_id": "20", "type_name": "大陆剧"},
			{"type_id": "21", "type_name": "港剧"},
			{"type_id": "22", "type_name": "韩剧"},
			{"type_id": "23", "type_name": "美剧"},
			{"type_id": "24", "type_name": "日剧"},
			{"type_id": "25", "type_name": "英剧"},
			{"type_id": "26", "type_name": "台剧"},
			{"type_id": "27", "type_name": "其它剧"},
			{"type_id": "top", "type_name": "排行榜"},
			{"type_id": "new", "type_name": "最近更新"},
		]

	def _get(self, url, referer=None, asjson=False):
		headers = dict(self.headers)
		if referer: headers["Referer"] = referer
		for i in range(3):
			try:
				r = self.fetch(url, headers=headers, timeout=15, verify=False)
				if not asjson:
					return r.text
				try: return r.json()
				except Exception: return {}
			except Exception as e:
				if i == 2: break
				time.sleep(1.5)
		return {} if asjson else ""

	def _post(self, url, payload, referer):
		for i in range(3):
			try:
				r = self.post(url, json=payload, headers={"Content-Type": "application/json", "Referer": referer}, timeout=20, verify=False)
				if r.status_code == 200:
					try: return r.json()
					except Exception: return {}
			except Exception:
				pass
			if i == 2: break
			time.sleep(1.5)
		return {}

	def _fix(self, u):
		if not u: return ""
		if u.startswith("//"): return "https:" + u
		if u.startswith("/"): return self.host + u
		return u

	def _cards(self, html):
		if not html: return []
		tree = etree.HTML(html)
		out, seen = [], set()
		for li in tree.xpath('//ul[contains(@class,"v_list")]//li'):
			try:
				a = li.xpath('.//a[contains(@href,"/movie/")]')
				if not a: continue
				a = a[0]
				m = re.search(r'/movie/(\d+)\.html', a.get("href", ""))
				if not m or m.group(1) in seen: continue
				seen.add(m.group(1))
				pic = (a.xpath('.//img/@data-original') or a.xpath('.//img/@src') or ["", ])[0]
				title = a.get("title", "").strip() or "".join(a.xpath('.//img/@alt')).strip()
				if not title: continue
				rem = "".join(li.xpath('.//*[contains(@class,"v_note")]//text()')).strip()
				out.append({"vod_id": m.group(1), "vod_name": title, "vod_pic": self._fix(pic), "vod_remarks": rem})
			except Exception:
				continue
		return out

	def homeContent(self, filter):
		return {"class": self.categories, "list": self._cards(self._get(self.host)), "filters": {}}

	def homeVideoContent(self):
		return {"list": self._cards(self._get(self.host))}

	def categoryContent(self, tid, pg, filter, extend):
		pg = int(pg or 1)
		if tid in ("top", "new"):
			url = f"{self.host}/{tid}.html"
			return {"page": pg, "pagecount": 9999, "limit": 24, "total": 999999, "list": self._text_top(self._get(url))}
		url = f"{self.host}/list/{tid}.html" if pg == 1 else f"{self.host}/list/{tid}-{pg}.html"
		return {"page": pg, "pagecount": 9999, "limit": 24, "total": 999999, "list": self._cards(self._get(url))}

	def _text_top(self, html):
		if not html: return []
		tree = etree.HTML(html)
		out, seen = [], set()
		for li in tree.xpath('//*[contains(@class,"text_list")]//li'):
			try:
				a = li.xpath('.//a[contains(@href,"/movie/")]')
				if not a: continue
				a = a[0]
				m = re.search(r'/movie/(\d+)\.html', a.get("href", ""))
				if not m or m.group(1) in seen: continue
				seen.add(m.group(1))
				title = "".join(a.xpath(".//text()")).strip() or a.get("title", "").strip()
				if not title: continue
				out.append({"vod_id": m.group(1), "vod_name": title, "vod_pic": "", "vod_remarks": "".join(li.xpath('.//*[contains(@class,"v_note")]//text()')).strip()})
			except Exception:
				continue
		return out

	def detailContent(self, ids):
		vid = ids[0]
		html = self._get(f"{self.host}/movie/{vid}.html")
		result = {"list": []}
		if not html: return result
		tree = etree.HTML(html)
		name = "".join(tree.xpath('//h1[contains(@class,"v_title")]//a/text() | //h1[contains(@class,"v_title")]/text()')).strip()
		pic = "".join(tree.xpath('//*[contains(@class,"m_background")]/@style'))
		pm = re.search(r'url\(["\']?([^"\')]+)', pic)
		pic = pm.group(1) if pm else "".join(tree.xpath('//*[contains(@class,"v_info")]//img/@data-original | //*[contains(@class,"v_info")]//img/@src'))
		froms = [x for x in ["".join(x.xpath(".//text()")).strip() for x in tree.xpath('//*[contains(@class,"from_list")]//li')] if x]
		li_blocks = []
		for li in tree.xpath('//*[@id="play_link"]/li | //*[contains(@class,"play_list")]/li'):
			eps = []
			for a in li.xpath('.//a[contains(@href,"/play/")]'):
				nm = "".join(a.xpath(".//text()")).strip() or "播放"
				eps.append(f'{nm}${self._fix(a.get("href",""))}')
			if eps: li_blocks.append("#".join(eps))
		if not li_blocks:
			eps = [f'{"".join(a.xpath(".//text()")).strip() or "0"}${self._fix(a.get("href",""))}' for a in tree.xpath('//*[contains(@class,"play_list")]//a[contains(@href,"/play/")]')]
			if eps: li_blocks.append("#".join(eps))
		if not li_blocks: return result
		if len(li_blocks) == 1 and len(froms) > 1:
			froms = ["线路1"]
		sources = froms if froms else ["线路1"]
		info = {"vod_id": vid, "vod_name": name, "vod_pic": self._fix(pic),
				"vod_play_from": "$$$".join(sources), "vod_play_url": "$$$".join(li_blocks)}
		meta = re.search(r'</h1>.*?<p>(.*?)</p>', html, re.S)
		if meta:
			txt = re.sub(r'<[^>]+>', '', meta.group(1))
			txt = re.sub(r'\s*剧情[简繁]?介.*$', '', txt)
			def _fac(ck):
				m2 = re.search(ck + r'\s*[:：]\s*([^/|<]+)', txt)
				return m2.group(1).strip() if m2 else ""
			info["vod_director"] = _fac("导演")
			info["vod_actor"] = _fac("主演")
			info["vod_remarks"] = _fac("状态")
			segs = [s.strip() for s in re.split(r'[/|]', txt) if s.strip()]
			segs = [s for s in segs if not re.match(r'^[\d.]+分$', s)]
			year = next((s for s in segs if re.fullmatch(r'(19|20)\d{2}', s)), "")
			rest = [s for s in segs if s != year and "导演" not in s and "主演" not in s and "状态" not in s]
			if len(segs) > 0:
				info["vod_area"] = rest[0] if rest else info.get("vod_area", "")
				info["vod_class"] = rest[1] if len(rest) > 1 else info.get("vod_class", "")
				info["vod_year"] = year
		result["list"].append(info)
		return result

	def _searchContent_raw(self, key, quick, pg="1"):
		url = f"{self.host}/s/{quote(key)}----------.html"
		return {"list": self._cards(self._get(url)), "page": int(pg)}

	def playerContent(self, flag, id, vipFlags):
		url = self._fix(id)
		html = self._get(url)
		play = self._grab_m3u8(html) if html else ""
		if not play:
			fr = re.search(r'<iframe[^>]+src=["\']?([^>"\'\s]+)', html or "")
			if fr:
				fsrc = self._fix(str(fr.group(1)))
				play = fsrc if ".m3u8" in fsrc else ""
				if not play and "hhjx.hhplayer.com" in fsrc:
					play = self._hhjx_resolve(fsrc, referer=url)
				if not play:
					h2 = self._get(fsrc, referer=url)
					play = self._grab_m3u8(h2) if h2 else ""
				if not play:
					h2 = h2 or self._get(fsrc, referer=url)
					mm = re.search(r'["\']?(https?://[^\s"\']+\.(?:mp4|mkv|flv)[^\s"\']*)["\']', h2)
					play = mm.group(1) if mm else ""
		if play and ("http://" not in play and "https://" not in play):
			play = ""
		if play and not play.startswith("http"):
			mm = re.search(r'(https?://[^\s"\']+)', play)
			play = mm.group(1) if mm else play
		header = {"User-Agent": "Mozilla/5.0"}
		if play:
			hm = re.search(r'https?://([^/]+)', play)
			header["Referer"] = f"https://{hm.group(1)}/" if hm else self.host
		return {"parse": 0, "url": play, "header": json.dumps(header)}

	def _hhjx_resolve(self, pgsrc, referer=""):
		try:
			import json
			html = self._get(pgsrc, referer=referer)
			bs = re.search(r'__HHJX_BOOTSTRAP__=(\{.*?\});', html or "", re.S)
			if not bs: return ""
			cfg = json.loads(bs.group(1))
			host = re.match(r'(https?://[^/]+)', pgsrc).group(1)
			payload = {"url": cfg["url"], "t": cfg["t"], "key": cfg["key"], "client_fallback": False}
			j = self._post(host + "/api/parse", payload, pgsrc)
			if j.get("ext") == "youku": return ""
			return j.get("url", "") if j.get("ok") or j.get("code") == 200 else ""
		except Exception:
			return ""

	def _grab_m3u8(self, html):
		if not html: return ""
		for pat in [r'(https?://[^\s"\'<>]+\.m3u8[^\s"\'<>]*)',
					r'["\'](https?://[^\s"\'<>]+\.m3u8[^\s"\'<>]*)["\']',
					r'(?:player_?\w+|url)\s*[:=]\s*["\']([^"\']+\.m3u8[^"\']*)["\']',
					r'var\s+\w+\s*=\s*["\']([^"\']+\.m3u8[^"\']*)["\']']:
			m = re.search(pat, html, re.I)
			if m:
				u = m.group(1)
				if u.startswith("//"): return "https:" + u
				if u.startswith("http"): return u
		return ""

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