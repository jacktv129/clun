#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
粤漫之家(ymvid.com) 爬虫 - PyQuery版本（增强调试版）
专注粤语动漫资源的爬取
"""
import json
import re
import sys
from urllib.parse import urljoin, quote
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
    """粤漫之家爬虫类"""

    def __init__(self):
        self.host = 'https://www.ymvid.com'
        self.headers = {
            'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36',
            'Referer': f'{self.host}/',
            'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
            'Accept-Language': 'zh-CN,zh;q=0.9,en;q=0.8',
            'Accept-Encoding': 'gzip, deflate, br',
            'Connection': 'keep-alive',
            'Upgrade-Insecure-Requests': '1',
            'Cache-Control': 'max-age=0'
        }
        self.debug_mode = True

    def init(self, extend='{}'):
        """初始化配置"""
        try:
            config = json.loads(extend)
            self.proxies = config.get('proxy', {})
        except:
            self.proxies = {}

    def getName(self):
        """返回爬虫名称"""
        return "粤漫之家"

    # ==================== 核心功能方法 ====================

    def homeContent(self, filter):
        """获取首页分类和筛选配置"""
        result = {}

        # 分类配置
        categories = {
            "全部动画": "1",
            "粤语动画": "1-c1",
            "国语动画": "1-c2",
            "连载中": "1-s1",
            "已完结": "1-s2"
        }

        classes = []
        for name, tid in categories.items():
            classes.append({
                'type_id': tid,
                'type_name': name
            })

        result['class'] = classes

        # 筛选器配置
        if filter:
            result['filters'] = {
                '1': [
                    {
                        'key': 'c',
                        'name': '语言',
                        'value': [
                            {'n': '全部', 'v': '0'},
                            {'n': '粤语', 'v': '1'},
                            {'n': '国语', 'v': '2'}
                        ]
                    },
                    {
                        'key': 's',
                        'name': '状态',
                        'value': [
                            {'n': '全部', 'v': '0'},
                            {'n': '连载', 'v': '1'},
                            {'n': '完结', 'v': '2'},
                            {'n': '未播放', 'v': '3'}
                        ]
                    }
                ]
            }

        return result

    def homeVideoContent(self):
        """获取首页推荐视频"""
        try:
            response = self.fetch(self.host)
            if not response:
                self.log("❌ 无法获取首页内容")
                return {'list': []}

            html = pq(response.text)

            # 查找所有视频链接
            all_links = html('a[href*="/play/"]')
            self.log(f"首页找到 {len(all_links)} 个play链接")

            videos = []
            processed_ids = set()

            for link in all_links.items():
                try:
                    video = self._parse_video_item(link, html)
                    if video.get('vod_id') and video['vod_id'] not in processed_ids:
                        processed_ids.add(video['vod_id'])
                        videos.append(video)
                        if len(videos) >= 20:  # 首页最多20个
                            break
                except Exception as e:
                    continue

            self.log(f"✅ 首页成功提取 {len(videos)} 个视频")
            return {'list': videos}

        except Exception as e:
            self.log(f"❌ homeVideoContent错误: {e}")
            return {'list': []}

    def categoryContent(self, tid, pg, filter, extend):
        """获取分类内容"""
        try:
            pg = int(pg)

            # 构建URL (站点已改版: /list/1/c{c}-s{s}-v0-l0-t0-y0/time_desc)
            _map = {'1': 'c0-s0', '1-c1': 'c1-s0', '1-c2': 'c2-s0',
                    '1-s1': 'c0-s1', '1-s2': 'c0-s2'}
            _seg = _map.get(str(tid), 'c0-s0')
            url = f'{self.host}/list/1/{_seg}-v0-l0-t0-y0/time_desc'

            self.log(f"📍 分类URL: {url}")

            response = self.fetch(url)
            if not response:
                return self._empty_result(pg)

            html = pq(response.text)

            # 查找所有视频链接
            all_links = html('a[href*="/play/"]')
            self.log(f"分类页找到 {len(all_links)} 个play链接")

            videos = []
            processed_ids = set()

            for link in all_links.items():
                try:
                    video = self._parse_video_item(link, html)
                    if video.get('vod_id') and video['vod_id'] not in processed_ids:
                        processed_ids.add(video['vod_id'])
                        videos.append(video)
                except:
                    continue

            self.log(f"✅ 分类页成功提取 {len(videos)} 个视频")

            return {
                'list': videos,
                'page': pg,
                'pagecount': 9999,
                'limit': 24,
                'total': 999999
            }

        except Exception as e:
            self.log(f"❌ categoryContent错误: {e}")
            return self._empty_result(int(pg) if isinstance(pg, str) else pg)

    def detailContent(self, ids):
        """获取视频详情"""
        try:
            video_id = ids[0]
            url = f'{self.host}/play/{video_id}'

            response = self.fetch(url)
            if not response:
                return {'list': []}

            html = pq(response.text)

            # 提取基本信息
            vod = {
                'vod_id': video_id,
                'vod_name': html('h1').text() or '未知',
                'vod_content': html('.vod_content').text() or html('.description').text() or '',
                'vod_pic': '',
                'type_name': '动画',
                'vod_year': '',
                'vod_area': '',
                'vod_remarks': '',
                'vod_actor': '',
                'vod_director': ''
            }

            # 提取封面图
            for img in html('img').items():
                img_src = img.attr('data-src') or img.attr('src') or ''
                if img_src and 'logo' not in img_src.lower() and img_src.startswith('http'):
                    if any(keyword in img_src for keyword in ['poster', 'cover', 'thumb']):
                        vod['vod_pic'] = img_src
                        break
                    elif not vod.get('vod_pic'):
                        vod['vod_pic'] = img_src

            # 提取播放源和剧集
            play_from, play_url = self._extract_play_info(html, video_id)

            if play_from and play_url:
                vod['vod_play_from'] = '$'.join(play_from)
                vod['vod_play_url'] = '$'.join(play_url)
                self.log(f"✅ 提取到 {len(play_from)} 个播放源")
            else:
                vod['vod_play_from'] = '默认'
                vod['vod_play_url'] = f"播放${video_id}"
                self.log("⚠️ 未找到播放列表")

            return {'list': [vod]}

        except Exception as e:
            self.log(f"❌ detailContent错误: {e}")
            import traceback
            self.log(traceback.format_exc())
            return {'list': []}

    def _searchContent_raw(self, key, quick, pg='1'):
        """搜索功能"""
        try:
            search_url = f'{self.host}/search/{quote(key)}/'
            if pg != '1':
                search_url = f'{self.host}/search/{quote(key)}/page/{pg}/'

            response = self.fetch(search_url)
            if not response:
                return {'list': [], 'page': pg}

            html = pq(response.text)

            all_links = html('a[href*="/play/"]')
            self.log(f"搜索'{key}'找到 {len(all_links)} 个链接")

            videos = []
            processed_ids = set()

            for link in all_links.items():
                try:
                    video = self._parse_video_item(link, html)
                    if video.get('vod_id') and video['vod_id'] not in processed_ids:
                        processed_ids.add(video['vod_id'])
                        videos.append(video)
                except:
                    continue

            self.log(f"✅ 搜索找到 {len(videos)} 个结果")
            return {'list': videos, 'page': pg}

        except Exception as e:
            self.log(f"❌ searchContent错误: {e}")
            return {'list': [], 'page': pg}

    def playerContent(self, flag, id, vipFlags):
        """获取播放链接"""
        try:
            if not id.startswith('http'):
                play_url = f'{self.host}/play/{id}'
            else:
                play_url = id

            response = self.fetch(play_url)
            if not response:
                return {'parse': 1, 'url': play_url, 'header': self.headers}

            # 尝试提取直链
            real_url = self._extract_video_url(response.text)

            if real_url:
                self.log(f"✅ 提取到直链: {real_url[:50]}...")
                return {'parse': 0, 'url': real_url, 'header': self.headers}
            else:
                self.log(f"⚠️ 未找到直链，使用嗅探模式")
                return {'parse': 1, 'url': play_url, 'header': self.headers}

        except Exception as e:
            self.log(f"❌ playerContent错误: {e}")
            return {'parse': 1, 'url': id, 'header': self.headers}

    # ==================== 辅助方法 ====================

    def fetch(self, url, headers=None, timeout=15):
        """统一的HTTP请求方法"""
        if headers is None:
            headers = self.headers

        try:
            response = requests.get(
                url,
                headers=headers,
                proxies=self.proxies,
                timeout=timeout,
                verify=False
            )

            if response.status_code != 200:
                self.log(f"⚠️ HTTP {response.status_code}: {url}")

            response.raise_for_status()
            return response
        except Exception as e:
            self.log(f"❌ 请求失败: {e}")
            return None

    def _parse_video_item(self, item, html=None):
        """解析视频列表项"""
        video = {}

        try:
            # 获取href
            href = item.attr('href') or ''
            if href and '/play/' in href:
                match = re.search(r'/play/(\d+)', href)
                if match:
                    video['vod_id'] = match.group(1)

                    # 提取标题 (改版后标题在 img alt / title 链接里)
                    _img0 = item.find('img')
                    title = ((_img0.attr('alt') if _img0 else '') or
                            item.attr('title') or
                            ' '.join(item.text().split()))

                    if title and len(title) > 1:
                        video['vod_name'] = title

                    # 提取图片
                    img = item.find('img')
                    if img:
                        img_src = img.attr('data-src') or img.attr('src')
                        if img_src:
                            video['vod_pic'] = urljoin(self.host, img_src)

        except Exception as e:
            if self.debug_mode:
                self.log(f"解析视频项异常: {e}")

        return video

    def _extract_play_info(self, html, video_id):
        """提取播放源和剧集信息"""
        play_from = []
        play_url = []

        try:
            # 查找剧集列表
            all_episode_links = html('a[href*="/play/"]')
            self.log(f"详情页找到 {len(all_episode_links)} 个play链接")

            if len(all_episode_links) > 0:
                play_from.append('默认')
                episodes = []
                processed_ids = set()

                for link in all_episode_links.items():
                    href = link.attr('href')
                    if href:
                        match = re.search(r'/play/(\d+)', href)
                        if match:
                            ep_id = match.group(1)
                            if ep_id != video_id and ep_id not in processed_ids:
                                processed_ids.add(ep_id)
                                ep_name = link.text().strip()

                                # 有效的剧集名
                                if ep_name and len(ep_name) < 50:
                                    episodes.append(f"{ep_name}${ep_id}")
                                elif not ep_name:
                                    episodes.append(f"第{len(episodes)+1}集${ep_id}")

                if episodes:
                    play_url.append('#'.join(episodes))
                    self.log(f"✅ 提取到 {len(episodes)} 集")

        except Exception as e:
            self.log(f"提取播放信息失败: {e}")

        return play_from, play_url

    def _extract_video_url(self, html_content):
        """从HTML中提取视频播放链接"""
        patterns = [
            r'"url"\s*:\s*"([^"]+\.m3u8[^"]*)"',
            r'"url"\s*:\s*"([^"]+\.mp4[^"]*)"',
            r'"playUrl"\s*:\s*"([^"]+)"',
            r'var\s+url\s*=\s*["\']([^"\']+)["\']',
            r'src\s*:\s*["\']([^"\']+\.m3u8[^"\']*)["\']',
            r'https?://[^"\'<>\s]+\.m3u8[^"\'<>\s]*',
            r'https?://[^"\'<>\s]+\.mp4[^"\'<>\s]*'
        ]

        for pattern in patterns:
            matches = re.findall(pattern, html_content)
            if matches:
                url = matches[0].replace('\\/', '/')
                return url

        return ''

    def _empty_result(self, pg):
        """返回空结果"""
        return {
            'list': [],
            'page': pg,
            'pagecount': 1,
            'limit': 24,
            'total': 0
        }

    def log(self, message):
        """日志输出"""
        print(f"[粤漫之家] {message}")

    # ==================== 框架必需方法 ====================

    def isVideoFormat(self, url):
        """判断URL是否为视频格式"""
        video_formats = ['.m3u8', '.mp4', '.flv', '.ts']
        return any(fmt in url.lower() for fmt in video_formats)

    def manualVideoCheck(self):
        """是否需要手动检查视频"""
        return False

    def localProxy(self, param):
        """本地代理功能"""
        pass

    def destroy(self):
        """清理资源"""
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
