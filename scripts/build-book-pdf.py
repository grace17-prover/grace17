#!/usr/bin/env python3
# Build the PDF of the book Mathematics in Grace17 from the built site.
# Part of the Grace17 proof assistant for mathematics based on set theory.
# Copyright (c) 2026 Grant Passmore.
# Released under the Apache License 2.0. See LICENSE in the repository root.
# Authors: Grant Passmore
#
# Run after scripts/build-site.ts (npm run build:site runs both). It reads the
# book's pages, version and chapter list from build/site/docs and prints them
# with headless Chrome:
#
#   python3 scripts/build-book-pdf.py
#       the edition to read online, with its cover, at
#       build/site/book/mathematics-in-grace17.pdf (grace17.org/book/...)
#   python3 scripts/build-book-pdf.py --print [--front FILE]
#       the interior for a printed copy, without a cover (the printer takes
#       the cover separately), at build/book/mathematics-in-grace17-interior.pdf;
#       FILE is HTML placed after the copyright page, kept outside the
#       repository.
#
# Chrome prints the book twice, since it has no target-counter(). The site
# build wraps the first character of each place the index refers to in an
# <ix-m data-n="N"> element (scripts/book-index.ts). The first printing sets
# a tiny token there, absolutely positioned so that it moves nothing, and
# pdftotext reads the page of each token and of each chapter's opening; the
# book prints counter(page) from its first page, so a page's place in the
# file is its number. The second printing is the same document with the
# tokens hidden, the page numbers filled into the Contents, and the Index
# appended: the Index comes last, so it cannot move a page before it, and
# the build warns if any page before it changed.
#
# CHROME names the Chrome or Chromium binary when it is not in the usual place.
# pdftotext (poppler) must be on the PATH.
# The book's text and figures are (c) Grant Olney Passmore, all rights
# reserved; see docs/mathematics.md#copyright.

import argparse, html, json, os, pathlib, re, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SITE = ROOT / 'build/site/docs'
parser = argparse.ArgumentParser(description='Build the PDF of Mathematics in Grace17 from build/site.')
parser.add_argument('--print', dest='printed', action='store_true', help='the interior of a printed copy, without a cover')
parser.add_argument('--front', type=pathlib.Path, help='HTML to place after the copyright page (printed copy only)')
parser.add_argument('--keep-first', type=pathlib.Path, help='also write the first printing, with its index tokens, here')
args = parser.parse_args()
if not (SITE / 'book.json').exists():
    sys.exit('build-book-pdf: build/site/docs/book.json is missing; run scripts/build-site.ts first')
BOOK = json.loads((SITE / 'book.json').read_text())
chapters = [c['page'].replace('.html', '.md') for c in BOOK['chapters']]
labels = {}
for c in BOOK['chapters'][1:]:
    n = c['number']
    labels[c['page'].replace('.html', '.md')] = f'Chapter {n}' if n.isdigit() else n

def print_links(h, labels):
    pages = {c.replace('.md', '.html'): l for c, l in labels.items()}
    def one(m):
        href, text = m.group(1), m.group(2)
        numbered = re.match(r'\s*\(\d+\)', h[m.end():]) is not None   # "[Games](math-games.md) (15)"
        numbered = numbered or re.fullmatch(r'\s*(chapters?|appendix)\s+[\dA-Z]+\s*', re.sub('<[^>]+>', '', text), re.I) is not None   # "[chapter 10](…)"
        page = href.split('#')[0]
        if href.startswith('#') or page in ('', 'mathematics.html') or 'workbench/' in href:
            return text
        if page in pages:
            lab = pages[page]
            return text if lab == 'Introduction' or numbered else f'{text} ({lab.lower() if lab.startswith("Chapter") else lab})'
        if href.startswith('http'):
            url = re.sub(r'^https?://(www\.)?', '', href).rstrip('/')
            return text if url in re.sub('<[^>]+>', '', text) else f'{text}<span class="url"> ({url})</span>'
        if href.startswith('../cumulus/'):
            return text
        if page.endswith('.html'):
            return f'{text}<span class="url"> (grace17.org/docs/{page[:-5]})</span>'
        return text
    return re.sub(r'<a (?![^>]*class="decl")[^>]*href="([^"]*)"[^>]*>(.*?)</a>', one, h, flags=re.S)

def md(path):
    page = (SITE / path.replace('.md', '.html')).read_text()
    h = re.search(r'<main class="doc">(.*?)</main>', page, re.S).group(1)
    h = re.sub(r'<div class="code-bar">.*?</div>', '', h, flags=re.S)       # Workbench buttons
    h = re.sub(r'<a class="anchor"[^>]*>.*?</a>', '', h)                     # heading anchors
    h = re.sub(r'<p>(Previous|Next):.*?</p>', '', h, flags=re.S)            # web navigation
    h = re.sub(r'<div class="book-hero">.*?<div class="book-get">.*?</div>\s*</div>', '', h, flags=re.S)   # cover and download panel
    h = re.sub(r'<p><img src="images/book/cover.png"[^>]*></p>|<img src="images/book/cover.png"[^>]*>', '', h)
    h = h.replace('src="images/', f'src="{SITE}/images/')
    h = h.replace('<em>Try it.</em>', '<em>Try it in the Workbench.</em>')
    return h



def fit_code(h):
    """Fit each code block to the measure: shrink long blocks a little (not
    below 7 pt), and where a line still does not fit, wrap it with a hanging
    indent four columns past the line's own indentation."""
    def one(m):
        inner = m.group(2)
        plain = html.unescape(re.sub('<[^>]+>', '', inner))
        width = max((len(l) for l in plain.split('\n')), default=0)
        size = 8.2 if width <= 72 else max(7.0, round(8.2 * 72 / width, 2))
        lines = inner.rstrip('\n').split('\n')
        if any(l.count('<span') != l.count('</span>') for l in lines):
            body = inner                                  # a token spans lines: leave as is
        else:
            out = []
            for l in lines:
                text = html.unescape(re.sub('<[^>]+>', '', l))
                k = len(text) - len(text.lstrip(' '))
                l2 = re.sub(r'^((?:<[^>]+>)*) {%d}' % k, r'\1', l) if k else l
                out.append(f'<span class="ln" style="padding-left:{k + 4}ch;text-indent:-4ch">{l2 or "&#8203;"}</span>')
            body = ''.join(out)
        return f'<pre{m.group(1)} style="font-size:{size}pt"><code>{body}</code></pre>'
    return re.sub(r'<pre([^>]*)><code[^>]*>(.*?)</code></pre>', one, h, flags=re.S)


body = []
toc = []
for k, c in enumerate(chapters):
    h = print_links(fit_code(md(c)), labels)
    # A paragraph with long inline code cannot justify without rivers: set it ragged right.
    h = re.sub(r'<p>((?:(?!</p>).)*?<code>[^<]{16,}</code>.*?)</p>', r'<p class="rag">\1</p>', h, flags=re.S)
    if c == 'mathematics.md':
        h = re.sub(r'<p><strong>Before you begin\.</strong> The (?:<a[^>]*>)?Introduction(?:</a>)? tells',
                   '<p><strong>Before you begin.</strong> The Introduction, which follows, tells', h)
        # the web page's Copyright section is the print copyright page's job
        h = re.sub(r'<h2[^>]*id="copyright"[^>]*>.*?(?=<h2)', '', h, flags=re.S)
        body.append(f'<section class="front">{h}</section>'); continue
    label = labels[c]
    # web-only furniture: hover notes keep their text, profile cards become plain names
    h = re.sub(r'<span class="note"[^>]*>(.*?)</span>', r'\1', h, flags=re.S)
    h = re.sub(r'<a class="profile"[^>]*>(.*?)</a>', r'\1', h, flags=re.S)
    h = re.sub(r'<p><em>(Chapter \d+ of|Appendix [AB] of|The Introduction to) .*?</em></p>', '', h, count=1)
    title = re.search(r'<h1[^>]*>(.*?)</h1>', h, re.S).group(1)
    toc.append(('' if label == re.sub('<[^>]+>', '', title) else label, re.sub('<[^>]+>', '', title)))
    kicker = '' if label == 'Introduction' else label
    h = re.sub(r'<h1([^>]*)>(.*?)</h1>', rf'<div class="chapnum"><span class="ixw"><span class="ixm">IXMC{k}X</span></span>{kicker}</div><h1\1>\2</h1>', h, count=1)
    body.append(f'<section class="chapter">{h}</section>')
def _print_filter():
    import math
    c, n = math.cos(math.pi), math.sin(math.pi)
    hue = [[0.213 + c * 0.787 - n * 0.213, 0.715 - c * 0.715 - n * 0.715, 0.072 - c * 0.072 + n * 0.928],
           [0.213 - c * 0.213 + n * 0.143, 0.715 + c * 0.285 + n * 0.140, 0.072 - c * 0.072 - n * 0.283],
           [0.213 - c * 0.213 - n * 0.787, 0.715 - c * 0.715 + n * 0.715, 0.072 + c * 0.928 + n * 0.072]]
    t = 1.3
    sat = [[0.213 + 0.787 * t, 0.715 - 0.715 * t, 0.072 - 0.072 * t],
           [0.213 - 0.213 * t, 0.715 + 0.285 * t, 0.072 - 0.072 * t],
           [0.213 - 0.213 * t, 0.715 - 0.715 * t, 0.072 + 0.928 * t]]
    m = [[sum(sat[i][k] * hue[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    # invert first: c' = M (1 - c) = M·1 - M c
    return tuple(v for i in range(3) for v in (-m[i][0], -m[i][1], -m[i][2], 255 * sum(m[i])))
PRINT_FILTER = _print_filter()

def flatten_images(h):
    """The printed copy's figures: raster at 300 dpi on white, with no
    transparency, and large dark solid areas lightened so that standard colour
    ink does not warp the paper. Thin lines and lettering keep their colour."""
    from PIL import Image, ImageFilter, ImageChops
    out = ROOT / 'build/book/figures'
    out.mkdir(parents=True, exist_ok=True)
    done = {}
    def one(m):
        src = pathlib.Path(m.group(1))
        if src in done: return f'src="{done[src]}"'
        png = out / (src.stem + '.png')
        if src.suffix == '.svg':
            subprocess.run(['rsvg-convert', '-w', '2100', '-a', '-o', str(png), str(src)], check=True)
            im = Image.open(png)
        else:
            im = Image.open(src)
        im = im.convert('RGBA')
        # the screen's CSS filter, invert(1) hue-rotate(180deg) saturate(1.3),
        # done here, since Chrome prints a filtered image with a soft mask
        alpha = im.getchannel('A')
        im = im.convert('RGB').convert('RGB', PRINT_FILTER)
        im.putalpha(alpha)
        flat = Image.new('RGB', im.size, 'white')
        flat.paste(im, mask=im.getchannel('A'))
        # a pixel is in a solid dark area when its whole neighbourhood is dark
        light = flat.convert('L')
        solid = light.filter(ImageFilter.MaxFilter(15)).point(lambda v: 255 if v < 120 else 0)
        solid = solid.filter(ImageFilter.MaxFilter(15))
        flat = Image.composite(Image.blend(flat, Image.new('RGB', flat.size, 'white'), 0.45), flat, solid)
        flat.save(png, dpi=(300, 300))
        done[src] = png
        return f'src="{png}"'
    return re.sub(r'src="([^"]+\.(?:svg|png|jpe?g))"', one, h)

if args.printed:
    if shutil.which('rsvg-convert') is None:
        sys.exit('build-book-pdf: the printed copy needs rsvg-convert (librsvg) to flatten its figures')
    body = [flatten_images(b) for b in body]
toc.append(('', 'Index'))
def contents(pages):
    # the same boxes in both printings, so the numbers move nothing
    return '<section class="contents"><h1 class="toc">Contents</h1><ol>' + ''.join(
        f'<li><span class="lab">{html.escape(l if not l.startswith("Chapter") else l.split()[1])}</span><span class="t">{html.escape(t)}</span>'
        f'<span class="dots"></span><span class="pg">{pages[i] if pages else ""}</span></li>' for i, (l, t) in enumerate(toc)) + '</ol><p class="online">Every example in this book is online at grace17.org/book, where each one opens in the Workbench, the browser proof assistant: the <em>Try it</em> prompts are meant to be done there.</p></section>'
body.insert(1, '{{contents}}')
body = ''.join(body)
# each index mark: a token to find in the first printing, and the target of the Index's links
# (a wrapper set position: relative, so the token sits at the start of the
# occurrence even where a line breaks just before it)
inner = re.compile(r'<ix-m data-n="(\d+)">((?:(?!<ix-m).)*?)</ix-m>', re.S)
while inner.search(body):
    body = inner.sub(r'<span class="ixw" id="ix\1"><span class="ixm">IXM\1X</span>\2</span>', body)

css = r'''
@page { size: 7in 10in; margin: 0.85in 0.8in 0.9in 0.95in;
  @bottom-center { content: counter(page); font: 9pt "STIX Two Text"; color: #555; } }
@page :left  { margin-left: 0.8in; margin-right: 0.95in;
  @top-left { content: "Mathematics in Grace17"; font: italic 9pt "STIX Two Text"; color: #555; } }
@page :right { @top-right { content: string(chapter); font: italic 9pt "STIX Two Text"; color: #555; } }
@page plain { @bottom-center { content: none } @top-left { content: none } @top-right { content: none } }
@page cover { margin: 0; @bottom-center { content: none } @top-left { content: none } @top-right { content: none } }
@page chapter:first { @top-right { content: none } @top-left { content: none } }
body { margin: 0; }
html { font: 10.5pt/1.42 "STIX Two Text", Georgia, serif; color: #111; hyphens: auto; text-align: justify; }
.cover { page: cover; height: 10in; overflow: hidden; background: #f4ecdc; display: flex; justify-content: center; break-after: page; }
.cover img { height: 10in; }
.title { page: plain; break-before: right; break-after: page; text-align: center; padding-top: 2.4in; }
.title h1 { font-size: 30pt; font-weight: normal; font-style: italic; margin: 0; }
.title .sub { font-variant: small-caps; letter-spacing: .06em; margin-top: .6em; }
.dedication { page: plain; break-before: right; break-after: page; text-align: center; padding-top: 2.6in; font-style: italic; font-size: 12pt; line-height: 1.7; }
.dedication p { text-align: center; }
.copyright { page: plain; break-after: page; padding-top: 3.2in; font-size: 8pt; line-height: 1.4; text-align: left; hyphens: manual; }
.pcip { margin: 1em 0; } .pcip .head { font-variant: small-caps; letter-spacing: .04em; margin-bottom: .3em; }
.printing { letter-spacing: .25em; margin-top: 1.2em; }
.copyright p { margin: 0 0 .7em; text-align: left; }
.title .author { margin-top: 2.2in; letter-spacing: .12em; font-size: 11pt; }
section { break-before: right; }
section.chapter { page: chapter; }
.chapnum { font-variant: small-caps; letter-spacing: .12em; color: #a8321c; margin-top: 1.2in; font-size: 12pt; }
h1 { string-set: chapter content(); font-weight: normal; font-size: 24pt; margin: .2em 0 1.2em; text-align: left; }
h2 { font-size: 13pt; margin: 1.5em 0 .4em; break-after: avoid; text-align: left; }
h3 { font-size: 11pt; break-after: avoid; }
p { margin: 0 0 .55em; orphans: 3; widows: 3; }
p.rag { text-align: left; }
a { color: inherit; text-decoration: none; }
code { font-family: "JetBrains Mono", Menlo, monospace; font-size: 8.6pt; }
pre { font-size: 8.2pt; line-height: 1.35; background: #f6f3ec; border-left: 2px solid #3f8f7e;
      padding: .5em .8em; margin: .6em 0 .9em; white-space: pre-wrap; break-inside: avoid; text-align: left; }
pre code { font-size: inherit; }
pre .ln { display: block; }
pre, code { hyphens: none; -webkit-hyphens: none; }
.g17-keyword { color: #1f4e96; font-weight: 600; }
.g17-tactic { color: #0f6f63; }
.g17-type { color: #8a3a12; }
.g17-number { color: #6b3fa0; }
.g17-operator { color: #444; }
.g17-connective { color: #1f4e96; }
.g17-comment { color: #777; font-style: italic; }
.g17-string { color: #8a6412; }
a.decl { color: inherit; }
.url { font-size: .85em; color: #555; }
.fitch-proof { font-size: 8pt; border-top: .5px solid #999; margin: .6em 0; break-inside: avoid; }
.fitch-line > summary { display: grid; grid-template-columns: 2em minmax(0,1fr) auto; list-style: none; border-bottom: .5px solid #ddd; padding: .1em 0; }
.fitch-line > summary::-webkit-details-marker, .fitch-line > summary::marker { display: none; content: ''; }
.fitch-number { color: #777; text-align: right; padding-right: .6em; }
.fitch-formula { display: flex; } .fitch-rails { display: flex; } .fitch-rail { width: .8em; border-left: .5px solid #777; }
.fitch-line.scope-start .fitch-formula > code { border-top: .5px solid #3f8f7e; }
.fitch-justification { text-align: right; padding-left: .8em; white-space: nowrap; }
.fitch-justification strong { font-weight: 600; color: #1f4e96; } .fitch-justification small { color: #777; margin-left: .4em; }
.fitch-detail { display: none; }
.contents { break-before: right; } h1.toc { string-set: chapter "Contents"; }
.online { margin-top: 2em; font-size: 9.5pt; font-style: italic; text-align: left; }
.contents ol { list-style: none; padding: 0; margin-top: 1.5em; } .contents li { margin: .32em 0; font-size: 11pt; display: flex; align-items: baseline; }
.contents .lab { width: 6.5em; margin-right: 1em; color: #a8321c; font-variant: small-caps; letter-spacing: .05em; flex: none; }
.contents .t { flex: 0 1 auto; text-align: left; }
.contents .dots { flex: 1 0 1em; border-bottom: 1px dotted #888; margin: 0 .4em; min-width: 1em; align-self: flex-end; margin-bottom: .32em; }
.contents .pg { flex: none; width: 2em; text-align: right; font-variant-numeric: lining-nums tabular-nums; }
/* index marks: tokens found by pdftotext in the first printing, hidden in the second */
.ixw { position: relative; }
.ixm { position: absolute; left: 0; top: 0; width: 0; height: 0; overflow: visible; white-space: nowrap; font: 1pt/1 sans-serif; letter-spacing: normal; color: #000; text-indent: 0; }
.final .ixm { visibility: hidden; }
section.book-index { page: chapter; }
section.book-index h1 { margin-bottom: .8em; }
.ix-note { font-size: 9pt; font-style: italic; text-align: left; margin-bottom: 1.2em; }
.ix-cols { column-count: 2; column-gap: .3in; font-size: 8.6pt; line-height: 1.3; text-align: left; hyphens: manual; }
.ix-cols h2 { font-size: 11pt; margin: .9em 0 .3em; break-after: avoid; color: #a8321c; }
.ix-cols h2:first-child { margin-top: 0; }
.ix-cols p { margin: 0; padding-left: 1.2em; text-indent: -1.2em; text-align: left; orphans: 2; widows: 2; }
.ix-cols p.sub { padding-left: 2.2em; }
.ix-cols code { font-size: 7.6pt; }
.ix-cols b { font-weight: 700; }
figure.code { margin: .6em 0 .9em; }
figure.illustration { margin: 1em 0; text-align: center; break-inside: avoid; }
/* The web figures are drawn for a dark page; until the figure generator
   renders a paper palette, invert them for the page. */
figure.illustration img { max-width: 100%; max-height: 3.4in; filter: invert(1) hue-rotate(180deg) saturate(1.3); }
figcaption { font-size: 9pt; font-style: italic; color: #444; margin-top: .4em; text-align: center; }
table { border-collapse: collapse; font-size: 9.5pt; margin: .8em auto; }
td, th { border-bottom: .5px solid #999; padding: .25em .6em; }
ul, ol { padding-left: 1.4em; } li { margin-bottom: .2em; }
'''
if args.printed:   # the figures were recoloured by flatten_images
    css = css.replace('filter: invert(1) hue-rotate(180deg) saturate(1.3);', '')

title = '''<div class="title"><h1>Mathematics in Grace17</h1>
<div class="sub">Proving Beautiful Theorems in a Universe of Sets</div>
<div class="author">GRANT OLNEY PASSMORE</div></div>'''
copyright = f'''<div class="copyright">
<p>Published by Grant Olney Passmore and The Grace17 Collective<br>grace17.org</p>
<p>Copyright © 2027 by Grant Olney Passmore</p>
<p>All rights reserved. No part of this publication may be reproduced, stored in a retrieval system, or transmitted in any form or by any means without the prior written permission of the author, except as permitted below.</p>
<p>The Grace17 source code printed in this book, like Grace17 and its library Cumulus, is licensed under the Apache License, Version 2.0 (www.apache.org/licenses/LICENSE-2.0). The examples and exercises may be used, copied, and adapted under the terms of that license.</p>
<p>This version was typeset from Grace17 {BOOK['grace17']} (github.com/grace17-prover/grace17, commit {BOOK['commit']}). The book may be read online, free of charge, at grace17.org/book.</p>
<p>Cover and illustrations by the author, inspired (at least!) by Zermelo, Gödel, and Oliver Byrne's <em>The First Six Books of the Elements of Euclid</em> (1847).<br>
Typeset in STIX Two Text and JetBrains Mono.</p>
<p>Version {BOOK['version']}, revised {BOOK['revised']}</p>
</div>'''
front = args.front.read_text() if args.printed and args.front else ''
cover = '' if args.printed else f'<div class="cover"><img src="{SITE}/images/book/cover.png"></div>'
def document(pages=None, index='', final=False):
    return (f'<!doctype html><html lang="en"><meta charset="utf-8"><title>Mathematics in Grace17</title><style>{css}</style>'
            f'<body{" class=final" if final else ""}>{cover}{title}{copyright}{front}{body.replace("{{contents}}", contents(pages))}{index}</body></html>')

def index_section(marks):
    """The Index, from build/site/docs/book-index.json and the page of each mark."""
    data = json.loads((SITE / BOOK['index']).read_text())
    def refs(e):
        # one number per page, bold when the term is defined there
        best = {}
        for l in e['locators']:
            p = marks[str(l['n'])]
            if p not in best or (l['def'] and not best[p]['def']): best[p] = l
        return [f'<a href="#ix{l["n"]}">{f"<b>{p}</b>" if l["def"] else p}</a>' for p, l in sorted(best.items())]
    def line(e, sub=False):
        rs = refs(e)
        text = e['html'] + (', ' + ', '.join(rs) if rs else '')
        if e['see']: text += '. <em>See</em> ' + '; '.join(e['see'])
        if e['also']: text += '. <em>See also</em> ' + '; '.join(e['also'])
        return f'<p{" class=sub" if sub else ""}>{text}</p>' + ''.join(line(s, True) for s in e['subs'])
    letters = ''.join(f'<h2>{l["letter"]}</h2>' + ''.join(line(e) for e in l['entries']) for l in data['letters'])
    return ('<section class="book-index"><div class="chapnum"></div><h1>Index</h1>'
            '<p class="ix-note">A bold page number marks where a term is defined.</p>'
            f'<div class="ix-cols">{letters}</div></section>')

if args.printed:
    target = ROOT / 'build/book/mathematics-in-grace17-interior.pdf'
else:
    target = ROOT / 'build/site/book' / BOOK['pdf']
target.parent.mkdir(parents=True, exist_ok=True)
candidates = [os.environ.get('CHROME'), '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
              '/Applications/Chromium.app/Contents/MacOS/Chromium',
              shutil.which('google-chrome'), shutil.which('chromium'), shutil.which('chromium-browser')]
chrome = next((c for c in candidates if c and pathlib.Path(c).exists()), None)
if chrome is None:
    sys.exit('build-book-pdf: no Chrome or Chromium found; set CHROME to its binary')
def chrome_print(doc, pdf, work):
    page = pathlib.Path(work) / 'book.html'
    page.write_text(doc)
    subprocess.run([chrome, '--headless', '--disable-gpu', '--no-pdf-header-footer', f'--print-to-pdf={pdf}',
                    '--allow-file-access-from-files', f'file://{page}'], check=True, capture_output=True)

def page_texts(pdf):
    """The text of each page; the book prints counter(page) from its first page, so
    the page's place in the file is the number printed on it."""
    out = subprocess.run(['pdftotext', '-enc', 'UTF-8', str(pdf), '-'], check=True, capture_output=True, text=True).stdout
    return out.split('\f')[:-1]

if shutil.which('pdftotext') is None:
    sys.exit('build-book-pdf: pdftotext (poppler) is needed to find the page numbers')
with tempfile.TemporaryDirectory() as work:
    first = pathlib.Path(work) / 'first.pdf'
    chrome_print(document(), first, work)
    pages = page_texts(first)
    if args.keep_first is not None: shutil.copy(first, args.keep_first)
    marks, starts = {}, {}
    for number, text in enumerate(pages, 1):
        for m in re.finditer(r'IXM(C?\d+)X', text):
            if m.group(1).startswith('C'): starts.setdefault(int(m.group(1)[1:]), number)
            else: marks.setdefault(m.group(1), number)
    wanted = set(re.findall(r'id="ix(\d+)"', body))
    if wanted - set(marks):
        sys.exit(f'build-book-pdf: index marks not found in the first printing: {sorted(wanted - set(marks), key=int)}')
    # the Index opens on the page after the last (Chrome starts a section on
    # the next page, right or left); if it does not, print again with the
    # page it did open on
    index_page = len(pages) + 1
    for attempt in range(2):
        toc_pages = [starts[k] for k in sorted(starts)] + [index_page]
        chrome_print(document(toc_pages, index_section(marks), final=True), target, work)
        final = page_texts(target)
        opens = next((n for n in range(len(pages) + 1, len(final) + 1) if re.match(r'\s*(Mathematics in Grace17\s*)?Index\b', final[n - 1])), None)
        if opens in (None, index_page): break
        index_page = opens
    if opens != index_page:
        print(f'build-book-pdf: warning: the Index does not open on page {index_page}', file=sys.stderr)
    # the pages before the Index must be those of the first printing, but for
    # the numbers in the Contents (compared as words, since pdftotext may read
    # a page in another order)
    same = lambda t: sorted(re.sub(r'\d+', '', re.sub(r'IXMC?\d+X', ' ', t)).split())
    moved = [n for n in range(1, len(pages) + 1) if same(pages[n - 1]) != same(final[n - 1])]
    if moved:
        print(f'build-book-pdf: warning: the second printing moved text on pages {moved[:10]}', file=sys.stderr)
print(f'build-book-pdf: wrote {target.relative_to(ROOT)}, {len(final)} pages, the Index from page {index_page}')
