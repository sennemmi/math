"""Rebuild either or both manuscripts. Run with Python 3.10+ and Tectonic."""
from __future__ import annotations

import argparse
import logging
import re
import shutil
import subprocess
import sys
import tempfile
from io import BytesIO
from pathlib import Path

from pypdf import PdfReader, PdfWriter
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

fonts = Path(reportlab.__file__).parent / "fonts"
for face in ("Vera", "VeraBd"):
    pdfmetrics.registerFont(TTFont(face, str(fonts / (face + ".ttf"))))

ROOT = Path(__file__).resolve().parent
AUTHORS = "Li Derong and Feng Zixuan"
HEADS = {
    "A": "NEAR-FULL TRANSVERSALS",
    "B": "RAINBOW MATCHINGS IN MULTIPLICATIVE INTERVALS",
}
logging.getLogger("pypdf").setLevel(logging.ERROR)


def finish(source: Path, dest: Path, paper: str) -> None:
    reader = PdfReader(source)
    writer = PdfWriter(clone_from=reader)
    pages = len(writer.pages)
    assert pages >= 8 and reader.outline
    title = reader.metadata.title
    assert title and reader.metadata.author == AUTHORS
    writer.add_metadata({"/Title": title, "/Author": AUTHORS,
                         "/Subject": "Additive combinatorics and rainbow matchings"})
    for i, page in enumerate(writer.pages, 1):
        w, h = map(float, (page.mediabox.width, page.mediabox.height))
        buf = BytesIO()
        canvas = Canvas(buf, pagesize=(w, h), invariant=1, initialFontName="Vera")
        x = 26 * 72 / 25.4
        accent = HexColor("#086563")
        slate = HexColor("#3C5364")
        canvas.setStrokeColor(HexColor("#B8CECD"))
        canvas.setLineWidth(0.5)
        if i > 1:
            canvas.setFillColor(accent)
            canvas.setFont("VeraBd", 8.2)
            canvas.drawString(x, h-43, HEADS[paper])
            canvas.setFillColor(slate)
            canvas.setFont("Vera", 8.2)
            canvas.drawRightString(w-x, h-43, "Li Derong   /   Feng Zixuan")
            canvas.line(x, h-52, w-x, h-52)
        canvas.line(x, 48, w-x, 48)
        canvas.setFillColor(slate)
        canvas.setFont("Vera", 8.3)
        canvas.drawString(x, 33, "Finite abelian groups" if paper == "A"
                          else "Multiplicative combinatorics")
        canvas.setFillColor(accent)
        canvas.setFont("VeraBd", 8.4)
        canvas.drawRightString(w-x, 33, f"{i:02d}    /    {pages:02d}")
        canvas.save()
        page.merge_page(PdfReader(buf).pages[0])
    with dest.open("wb") as out:
        writer.write(out)
    saved = PdfReader(dest)
    assert len(saved.pages) == pages and saved.outline
    for i, page in enumerate(saved.pages, 1):
        txt = page.extract_text()
        if "??" in txt or len(txt) < 100:
            raise RuntimeError(f"Please inspect page {i}")
    print(f"{paper}   {pages} pages   {title}", flush=True)


def build(paper: str, checks: bool) -> None:
    folder = ROOT / paper
    if checks:
        for script in sorted(folder.glob("verify*.py")):
            subprocess.run([sys.executable, "-X", "utf8", str(script)],
                           cwd=folder, check=True)
    with tempfile.TemporaryDirectory(prefix="lf-paper-") as tmp:
        work = Path(tmp)
        for src in folder.glob("*.tex"):
            shutil.copyfile(src, work / src.name)
        (work / "journalheads.flag").touch()
        subprocess.run(["tectonic", "--untrusted", "--keep-logs", "main.tex"],
                       cwd=work, check=True)
        texlog = (work / "main.log").read_text(encoding="utf-8", errors="replace")
        issues = re.findall(r"^.*(?:Overfull|undefined references|undefined on input|Missing character:|multiply defined).*$",
                            texlog, re.MULTILINE)
        if issues:
            raise RuntimeError("\n".join(issues))
        finish(work / "main.pdf", work / "final.pdf", paper)
        shutil.copyfile(work / "final.pdf", folder / "main.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=["A", "B", "both"], default="both", nargs="?")
    parser.add_argument("--check", action="store_true", help="run numerical checks first")
    args = parser.parse_args()
    for name in ("AB" if args.paper == "both" else args.paper):
        build(name, args.check)
