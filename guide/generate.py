#!/usr/bin/env python3
"""Build the offline article and Lean readers from the checked source files."""
import argparse
from html import escape, unescape
from pathlib import Path
import re
import subprocess
import sys

from reader import Reader, anchor, require
from explorer import Library

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import build


def header(page, title, name="Jan Vorel"):
    home = (ROOT / "index.html").read_text()
    mast = re.search(r'<a class="tg-skip".*?</header>', home, re.S)[0]
    mast = mast.replace(f'href="{page}.html"', f'href="{page}.html" aria-current="page"')
    style, body = ("explorer", "tg-home proofs") if page == "lean" else ("reader", "reading")
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light"><meta name="author" content="{escape(name)}">
<meta name="referrer" content="no-referrer">
<title>{escape(title)} · {escape(name)}</title>
<link rel="stylesheet" href="guide/main.css"><link rel="stylesheet" href="guide/{style}.css">
<script defer src="guide/{style}.js"></script>
</head><body class="{body}">{mast}
"""


def notes():
    mapping = {}
    for line in (HERE / "notes.txt").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            key, title, body, target = line.split("|")
            require(key not in mapping and all((title, body, target)), "Check reading note " + key)
            mapping[key] = (title, body, target)
    return mapping


def verify(pages, figures, reader):
    """Check links in the pages and those the readers assemble at run time."""
    identifiers = {}
    for name, html in pages.items():
        ids = re.findall(r' id="([^"]+)"', html)
        require(len(set(ids)) == len(ids), f"Duplicate ID in {name}")
        require(not re.search(r"@@[A-Z]+@@|ZZ(?:LINK|UNIT)\d+ZZ", html), f"Template residue in {name}")
        identifiers[name] = set(ids)

    def validate(name, link):
        if link.startswith(("mailto:", "https://")):
            return
        target, _, fragment = link.partition("#")
        target = target or name
        require(target in pages or target in figures or (ROOT / target).is_file(),
                f"Unknown file from {name}: {link}")
        if not fragment:
            return
        if target in reader.page_counts:
            require(fragment.startswith("page=") and 1 <= int(fragment[5:]) <= reader.page_counts[target],
                    f"Bad page {link}")
            return
        require(fragment in identifiers[target], f"Broken reference from {name}: {link}")

    for name, html in pages.items():
        for link in re.findall(r' (?:href|src)="([^"]+)"', html):
            validate(name, unescape(link))
    for item in reader.data.values():
        if "demo" in item:
            validate(reader.file, "index.html#" + item["demo"])
        if "page" in item:
            validate(reader.file, reader.pdf + "#page=" + item["page"])
    for topic in reader.topics.values():
        if "module" in topic:
            target = topic["direct"][0] if topic["direct"] else topic["module"]
            validate(reader.file, "lean.html#" + target)
    print("Validated file, equation, figure, module, source line and PDF links.")


def check_coverage(reader, library, guide):
    """Check result labels and proof destinations, leaving proof scope to human review."""
    source = (ROOT / "lean/COVERAGE.md").read_text()
    rows = re.findall(r"^\| \[([^]]+)\]\(\.\./letter.html#([^\)]+)\) \| "
                      r"(Component|Reuse|Written) \| (.*)$", source, re.M)
    claims = {key: item["label"] for key, item in reader.data.items()
              if key.startswith(("th-", "lem-", "cor-", "prop-"))}
    require(len(rows) == len(claims) and {key: title for title, key, *_ in rows} == claims,
            "The coverage map must list each numbered result once with its printed number")
    scope = (ROOT / "paper/verification.tex").read_text()
    table = scope.split(r"\midrule")[1].split(r"\bottomrule")[0]
    primary = {anchor(k) for k in re.findall(r"\\ref\{([^}]+)\}", table)}
    require(primary == {key for _, key, status, _ in rows if status == "Component"},
            "The proof table in Appendix I differs from the coverage map")
    for title, key, status, body in rows:
        names = re.findall(r"\[([^]]+)\]\(\.\./lean.html#([^)]+)\)", body)
        require(bool(names) == (status != "Written"), "Check formal references for " + title)
        for name, line in names:
            require(name in library.proofs and library.proofs[name][0] == line,
                    f"Check coverage link {name} in {title}")
        target = guide[key][2]
        if target != "-" and not target.startswith("checks/"):
            require(target in dict(names), f"Reader and coverage links differ for {title}")
    require(f"{library.count} named Lean results" in scope and
            f"{len(rows)} numbered statements" in scope, "Update the inventory in Appendix I")
    checked = sum(status != "Written" for _, _, status, _ in rows)
    print(f"Coverage links and numbering matched for {len(rows)} results. "
          f"{checked} have Lean components. The map lists the remaining written steps.")


def generate(work):
    library = Library()
    guide = notes()
    reader = Reader(build.markers(work), build.PDF, guide, library)
    keys = {anchor(k) for k in reader.labels} | {"abstract"}
    require(keys <= guide.keys(), "Missing reading notes " + str(sorted(keys - guide.keys())))
    pages = {"index.html": (ROOT / "index.html").read_text(),
             reader.file: reader.render(header("letter", reader.title, reader.name)),
             "lean.html": library.render(header("lean", "Lean proof explorer"))}
    check_coverage(reader, library, guide)
    for _, _, target in guide.values():
        if target.startswith("checks/"):
            require((ROOT / target).is_file(), "Missing program " + target)
        elif target != "-":
            library.target(target)
    figures = {}
    for name, source in reader.images.items():
        dest = work / Path(name).stem
        subprocess.run(["pdftoppm", "-r", "210", "-singlefile", "-png",
                        str(work / source), str(dest)], check=True)
        figures[name] = dest.with_suffix(".png").read_bytes()
    verify(pages, figures, reader)
    del pages["index.html"]
    return {**figures, **{name: ("\n".join(line.rstrip() for line in page.splitlines()).rstrip()
                                   + "\n").encode() for name, page in pages.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare generated pages without writing")
    args = parser.parse_args()
    with build.compiled(offline=True) as work:
        require((work / "article.pdf").read_bytes() == (ROOT / build.PDF).read_bytes(),
                "Rebuild the PDF with build.py before generating the readers.")
        products = generate(work)
        for name, data in products.items():
            path = ROOT / name
            if args.check:
                require(path.is_file() and path.read_bytes() == data, f"Regenerate {name}")
            else:
                path.write_bytes(data)
        print("Checked" if args.check else "Generated", ", ".join(products))


if __name__ == "__main__":
    main()
