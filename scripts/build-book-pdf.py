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
# CHROME names the Chrome or Chromium binary when it is not in the usual place.
# The book's text and figures are (c) Grant Olney Passmore, all rights
# reserved; see docs/mathematics.md#copyright.

import argparse, html, json, os, pathlib, re, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SITE = ROOT / 'build/site/docs'
parser = argparse.ArgumentParser(description='Build the PDF of Mathematics in Grace17 from build/site.')
parser.add_argument('--print', dest='printed', action='store_true', help='the interior of a printed copy, without a cover')
parser.add_argument('--front', type=pathlib.Path, help='HTML to place after the copyright page (printed copy only)')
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
for c in chapters:
    h = print_links(fit_code(md(c)), labels)
    # A paragraph with long inline code cannot justify without rivers: set it ragged right.
    h = re.sub(r'<p>((?:(?!</p>).)*?<code>[^<]{16,}</code>.*?)</p>', r'<p class="rag">\1</p>', h, flags=re.S)
    if c == 'mathematics.md':
        h = re.sub(r'<p><strong>Before you begin\.</strong> The <a[^>]*>Introduction</a> tells',
                   '<p><strong>Before you begin.</strong> The Introduction, which follows, tells', h)
        # the web page's Copyright section is the print copyright page's job
        h = re.sub(r'<h2[^>]*id="copyright"[^>]*>.*?(?=<h2)', '', h, flags=re.S)
        body.append(f'<section class="front">{h}</section>'); continue
    label = labels[c]
    # web-only furniture: hover notes keep their text, profile cards become plain names
    h = re.sub(r'<span class="note"[^>]*>(.*?)</span>', r'\1', h, flags=re.S)
    h = re.sub(r'<a class="profile"[^>]*>(.*?)</a>', r'\1', h, flags=re.S)
    h = re.sub(r'<p><em>(Chapter \d+|Appendix [AB]) of .*?</em></p>', '', h, count=1)
    title = re.search(r'<h1[^>]*>(.*?)</h1>', h, re.S).group(1)
    toc.append((label, re.sub('<[^>]+>', '', title)))
    kicker = '' if label == 'Introduction' else label
    h = re.sub(r'<h1([^>]*)>(.*?)</h1>', rf'<div class="chapnum">{kicker}</div><h1\1>\2</h1>', h, count=1)
    body.append(f'<section class="chapter">{h}</section>')
contents = '<section class="contents"><h1 class="toc">Contents</h1><ol>' + ''.join(
    f'<li><span class="lab">{html.escape(l if not l.startswith("Chapter") else l.split()[1])}</span>{html.escape(t)}</li>' for l, t in toc) + '</ol><p class="online">Every example in this book is online at grace17.org/book, where each one opens in the Workbench, the browser proof assistant: the <em>Try it</em> prompts are meant to be done there.</p></section>'
body.insert(1, contents)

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
.contents ol { list-style: none; padding: 0; margin-top: 1.5em; } .contents li { margin: .45em 0; font-size: 11pt; display: flex; gap: 1em; }
.contents .lab { width: 6.5em; color: #a8321c; font-variant: small-caps; letter-spacing: .05em; flex: none; }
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
doc = f'<!doctype html><html lang="en"><meta charset="utf-8"><title>Mathematics in Grace17</title><style>{css}</style><body>{cover}{title}{copyright}{front}{"".join(body)}</body></html>'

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
with tempfile.TemporaryDirectory() as work:
    page = pathlib.Path(work) / 'book.html'
    page.write_text(doc)
    subprocess.run([chrome, '--headless', '--disable-gpu', '--no-pdf-header-footer', f'--print-to-pdf={target}',
                    '--allow-file-access-from-files', f'file://{page}'], check=True, capture_output=True)
print(f'build-book-pdf: wrote {target.relative_to(ROOT)}')
