#!/usr/bin/env python3
"""Programmatic acceptance gate for OurGoldbachProofs/anon-manuscript tool folders.

Checks repository-standard compliance in <0.2s without redundantly re-executing
heavy numerical computations already run by the authoring agent.
"""
from __future__ import annotations

import hashlib
import re
import shutil
import subprocess
import sys
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

REQUIRED_README_SECTIONS = [
    "主要结果",
    "Main results",
    "研究背景与证明方法",
    "Context and proof method",
    "构建与核验",
    "Build and verification",
    "提交与贡献",
    "Contributions and milestones",
    "论文、引用与许可证",
    "Paper, citation, and license",
]

FORBIDDEN_PAPER_AUX = {".aux", ".bbl", ".blg", ".fdb_latexmk", ".fls", ".log", ".out", ".toc"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def pdf_page_count(path: Path) -> int:
    data = path.read_bytes()
    if not data.startswith(b"%PDF-") or b"%%EOF" not in data[-2048:]:
        return -1
    if shutil.which("pdfinfo"):
        res = subprocess.run(
            ["pdfinfo", str(path)], capture_output=True, text=True, check=False
        )
        m = re.search(r"^Pages:\s+(\d+)", res.stdout, re.MULTILINE)
        if m:
            return int(m.group(1))
    # Fallback: count /Type /Page across raw bytes + Flate-decompressed object streams
    pages = len(re.findall(rb"/Type\s*/Page\b", data))
    if pages > 0:
        return pages
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", data, re.DOTALL):
        try:
            dec = zlib.decompress(m.group(1))
        except zlib.error:
            continue
        pages += len(re.findall(rb"/Type\s*/Page\b", dec))
    return pages


def check_folder(folder: Path) -> list[str]:
    errs: list[str] = []
    name = folder.name

    req_files = [
        folder / "README.md",
        folder / "MANUSCRIPT.md",
        folder / "paper" / "main.tex",
        folder / "paper" / "main.pdf",
        folder / "scripts" / "verify.py",
        folder / "scripts" / "verify.log",
    ]
    for p in req_files:
        if not p.is_file():
            errs.append(f"[{name}] missing required file: {p.relative_to(ROOT)}")
        elif p.stat().st_size == 0:
            errs.append(f"[{name}] empty file: {p.relative_to(ROOT)}")
    if errs:
        return errs

    # 1. Paper hygiene
    paper_dir = folder / "paper"
    stray = [p.name for p in paper_dir.iterdir() if p.suffix in FORBIDDEN_PAPER_AUX]
    if stray:
        errs.append(f"[{name}] stray LaTeX build artifacts in paper/: {sorted(stray)}")

    tex = (paper_dir / "main.tex").read_text(encoding="utf-8", errors="replace")
    if r"\author{OurGoldbachProofs}" not in tex:
        errs.append(f"[{name}] paper/main.tex missing \\author{{OurGoldbachProofs}}")
    for marker in ("FIXME", "TODO", "??"):
        if marker in tex:
            errs.append(f"[{name}] paper/main.tex contains unfinished marker '{marker}'")

    pages = pdf_page_count(paper_dir / "main.pdf")
    if pages <= 0:
        errs.append(f"[{name}] paper/main.pdf is not a valid multi-page PDF")

    # 2. Pen-and-paper manuscript check
    ms = (folder / "MANUSCRIPT.md").read_text(encoding="utf-8", errors="replace")
    if len(ms) < 4000:
        errs.append(f"[{name}] MANUSCRIPT.md too short ({len(ms)} chars < 4000)")

    # 3. README standard compliance + SHA-256 consistency with scripts/verify.log
    readme = (folder / "README.md").read_text(encoding="utf-8", errors="replace")
    if not readme.lstrip().startswith("# ") or "/" not in readme.splitlines()[0]:
        errs.append(f"[{name}] README.md H1 should be bilingual '# 中文 / English'")
    for sec in REQUIRED_README_SECTIONS:
        if sec not in readme:
            errs.append(f"[{name}] README.md missing standard section keyword: '{sec}'")

    log_sha = sha256_file(folder / "scripts" / "verify.log")
    if log_sha not in readme.lower():
        errs.append(
            f"[{name}] README.md does not record exact scripts/verify.log SHA-256 ({log_sha[:16]}...)"
        )

    return errs


def main() -> int:
    folders = sorted(
        p for p in ROOT.iterdir() if p.is_dir() and re.match(r"^\d{2}-", p.name)
    )
    if not folders:
        print("No numbered tool folders (01-..., 02-...) found.")
        return 1

    all_errs: list[str] = []
    for folder in folders:
        errs = check_folder(folder)
        if errs:
            all_errs.extend(errs)
            print(f"[FAIL] {folder.name} ({len(errs)} issues)")
            for e in errs:
                print(f"  - {e}")
        else:
            pages = pdf_page_count(folder / "paper" / "main.pdf")
            ms_kb = (folder / "MANUSCRIPT.md").stat().st_size / 1024
            sha = sha256_file(folder / "scripts" / "verify.log")[:12]
            print(
                f"[PASS] {folder.name}: PDF ~{pages}pp, MANUSCRIPT {ms_kb:.1f}KB, verify.log sha256={sha}..."
            )

    if all_errs:
        print(f"\nAcceptance gate FAILED with {len(all_errs)} issue(s).")
        return 1
    print(f"\nAcceptance gate PASSED for all {len(folders)} tool folder(s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
