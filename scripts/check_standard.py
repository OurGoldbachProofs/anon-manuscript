#!/usr/bin/env python3
"""Programmatic acceptance gate for OurGoldbachProofs/anon-manuscript tool folders.

Checks repository-standard compliance without redundantly re-executing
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


def is_lightweight(folder: Path) -> bool:
    return (folder / "lean").is_dir() and not (folder / "paper").exists()


def is_paper_and_lean(folder: Path) -> bool:
    return (folder / "lean").is_dir() and (folder / "paper").is_dir()


# Skip quoted strings when locating comments. Keep their content for the hygiene gate.
COMMENT_START = re.compile(r'"(?:[^"\\]|\\.)*"|--|/-')


def strip_lean_comments(source: str) -> str:
    parts = []
    start = pos = 0
    while match := COMMENT_START.search(source, pos):
        pos = match.end()
        if match[0].startswith('"'):
            continue
        parts.append(source[start:match.start()])
        if match[0] == "--":
            pos = source.find("\n", pos)
            if pos < 0:
                pos = len(source)
        else:
            depth = 1
            while depth:
                end = source.find("-/", pos)
                if end < 0:
                    raise ValueError("unterminated block comment")
                nested = source.find("/-", pos, end + 1)
                if nested < 0:
                    depth -= 1
                    pos = end + 2
                else:
                    depth += 1
                    pos = nested + 2
        parts.append(" " + "\n" * source.count("\n", match.start(), pos))
        start = pos
    return "".join(parts) + source[start:]


def check_lean(folder: Path) -> list[str]:
    """Check source hygiene only. The Lean compiler and axiom audit run separately."""
    name = folder.relative_to(ROOT)
    lean = folder / "lean"
    if any((base / ".lake").is_dir() for base in (folder, lean)):
        return [f"[{name}] unexpected .lake directory"]
    sources = sorted(
        path for path in lean.rglob("*.lean")
        if ".lake" not in path.relative_to(lean).parts and path.name != "lakefile.lean"
    )
    if not sources:
        return [f"[{name}] no Lean sources in lean/"]
    errs = []
    forbidden = re.compile(r"\b(?:sorry|admit|native_decide|axiom|Float)\b")
    if (lean / "lakefile.lean").is_file():
        sources.append(lean / "lakefile.lean")
    for path in sources:
        data = path.read_bytes()
        if not data.strip():
            errs.append(f"[{name}] empty file: {path.relative_to(folder)}")
        # Removing comments inserts whitespace, so no new token can be formed.
        if not any(data.find(word) >= 0 for word in (b"sorry", b"admit", b"native_decide", b"axiom", b"Float")):
            continue
        try:
            code = strip_lean_comments(data.decode("utf-8"))
        except ValueError as exc:
            errs.append(f"[{name}] {path.relative_to(folder)}: {exc}")
            continue
        for match in forbidden.finditer(code):
            line = code.count("\n", 0, match.start()) + 1
            errs.append(f"[{name}] {path.relative_to(folder)}:{line}: forbidden {match[0]}")
    return errs


def check_folder(folder: Path) -> list[str]:
    errs: list[str] = []
    name = folder.relative_to(ROOT)

    lightweight = is_lightweight(folder)
    req_files = [folder / "README.md"]
    combined = is_paper_and_lean(folder)
    if combined:
        req_files.extend(folder / path for path in (
            "paper/main.tex", "paper/main.pdf", "lean-toolchain", "lakefile.toml", "lake-manifest.json"
        ))
        if not any(p.is_file() and p.stat().st_size for p in (folder / "scripts").rglob("*.py")):
            errs.append(f"[{name}] missing non-empty Python verification script")
    elif not lightweight:
        req_files.extend([
            folder / "MANUSCRIPT.md",
            folder / "paper" / "main.tex",
            folder / "paper" / "main.pdf",
            folder / "scripts" / "verify.py",
            folder / "scripts" / "verify.log",
        ])
    for p in req_files:
        if not p.is_file():
            errs.append(f"[{name}] missing required file: {p.relative_to(ROOT)}")
        elif p.stat().st_size == 0:
            errs.append(f"[{name}] empty file: {p.relative_to(ROOT)}")
    if errs:
        return errs

    readme = (folder / "README.md").read_text(encoding="utf-8", errors="replace")
    if not readme.lstrip().startswith("# ") or "/" not in readme.splitlines()[0]:
        errs.append(f"[{name}] README.md H1 should be bilingual '# 中文 / English'")
    for sec in REQUIRED_README_SECTIONS:
        if sec not in readme:
            errs.append(f"[{name}] README.md missing standard section keyword: '{sec}'")

    if lightweight:
        return errs + check_lean(folder)

    # 1. Paper hygiene
    paper_dir = folder / "paper"
    stray = [p.name for p in paper_dir.rglob("*") if p.suffix in FORBIDDEN_PAPER_AUX]
    if stray:
        errs.append(f"[{name}] stray LaTeX build artifacts in paper/: {sorted(stray)}")

    tex = (paper_dir / "main.tex").read_text(encoding="utf-8", errors="replace")
    if r"\author{OurGoldbachProofs}" not in tex:
        errs.append(f"[{name}] paper/main.tex missing \\author{{OurGoldbachProofs}}")
    for marker in ("FIXME", "TODO", "??"):
        if marker in tex:
            errs.append(f"[{name}] paper/main.tex contains unfinished marker '{marker}'")

    pages = pdf_page_count(paper_dir / "main.pdf")
    if pages < 2:
        errs.append(f"[{name}] paper/main.pdf is not a valid multi-page PDF")

    if combined:
        return errs + check_lean(folder)

    # 2. Pen-and-paper manuscript check
    ms = (folder / "MANUSCRIPT.md").read_text(encoding="utf-8", errors="replace")
    if len(ms) < 4000:
        errs.append(f"[{name}] MANUSCRIPT.md too short ({len(ms)} chars < 4000)")

    log_sha = sha256_file(folder / "scripts" / "verify.log")
    if log_sha not in readme.lower():
        errs.append(
            f"[{name}] README.md does not record exact scripts/verify.log SHA-256 ({log_sha[:16]}...)"
        )

    return errs


def main() -> int:
    folders = [
        p
        for parent in (
            ROOT,
            ROOT / "elliott-extensions",
            ROOT / "conditional-reductions",
            ROOT / "intermediate-lemmas",
        )
        if parent.is_dir()
        for p in parent.iterdir()
        if re.match(r"^\d{2}-", p.name) and p.is_dir()
    ]
    folders.sort(key=lambda p: (int(p.name[:2]), p.relative_to(ROOT)))
    if not folders:
        print("No numbered tool folders (01-..., 02-...) found.")
        return 1

    all_errs: list[str] = []
    for folder in folders:
        name = folder.relative_to(ROOT)
        errs = check_folder(folder)
        if errs:
            all_errs.extend(errs)
            print(f"[FAIL] {name} ({len(errs)} issues)")
            for e in errs:
                print(f"  - {e}")
        elif is_paper_and_lean(folder):
            pages = pdf_page_count(folder / "paper" / "main.pdf")
            count = sum(1 for _ in (folder / "lean").rglob("*.lean"))
            print(f"[PASS] {name}: PDF {pages}pp, {count} Lean files (static checks)")
        elif is_lightweight(folder):
            print(f"[PASS] {name}: Lightweight Lean Tool (README and source hygiene)")
        else:
            pages = pdf_page_count(folder / "paper" / "main.pdf")
            ms_kb = (folder / "MANUSCRIPT.md").stat().st_size / 1024
            sha = sha256_file(folder / "scripts" / "verify.log")[:12]
            print(
                f"[PASS] {name}: PDF ~{pages}pp, MANUSCRIPT {ms_kb:.1f}KB, verify.log sha256={sha}..."
            )

    if all_errs:
        print(f"\nAcceptance gate FAILED with {len(all_errs)} issue(s).")
        return 1
    print(f"\nAcceptance gate PASSED for {len(folders)}/{len(folders)} tool folder(s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
