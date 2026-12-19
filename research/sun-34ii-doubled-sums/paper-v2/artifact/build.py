"""Compile in an isolated temporary directory using the supplied TeX only."""
from pathlib import Path
import os, re, shutil, subprocess, tempfile

root = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix="sun34-") as tmp:
    work = Path(tmp)
    shutil.copyfile(root / "main.tex", work / "main.tex")
    shutil.copytree(root / "sections", work / "sections")
    env = dict(os.environ)
    env.setdefault("SOURCE_DATE_EPOCH", "1797638400")
    subprocess.run(["tectonic", "--untrusted", "--keep-logs", "main.tex"],
                   cwd=work, env=env, check=True)
    log = (work / "main.log").read_text(encoding="utf8", errors="replace")
    issues = re.findall(r"^.*(?:Overfull|undefined references|undefined on input|Missing character:|multiply defined|^!).*$",
                        log, re.MULTILINE)
    if issues:
        raise RuntimeError("\n".join(issues))
    shutil.copyfile(work / "main.pdf", root / "main.pdf")
    print("Built main.pdf with no unresolved references, overflow or missing glyphs.")
