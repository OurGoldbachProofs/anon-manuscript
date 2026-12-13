# Repository Maintenance Guidelines (`OurGoldbachProofs/anon-manuscript`)

This repository archives analytic and multiplicative number theory manuscripts and formal Lean results, standalone pen-and-paper derivation notebooks (`MANUSCRIPT.md`), journal-ready LaTeX preprints (`paper/main.tex` / `paper/main.pdf`), and deterministic verification scripts (`scripts/verify.py` / `scripts/verify.log`).

## Organization Standard
All subfolders, READMEs, papers, citations, and evidence records in this repository MUST adhere to the official organization publication standard:
- **[OurGoldbachProofs / math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard)**

## Mandatory Per-Tool Directory Layout
Tools 00–07 and 11 live at the repository root. Tools 08–10 live under `intermediate-lemmas/`. Both layouts require the same bilingual README sections.

### Full Paper + Full Lean Formalization (P+L, e.g., 00)
Include a bilingual README, signed preprint with bibliography and multi-page PDF, complete Lean sources with VerifyAll.lean and upstream notices, root-level lean-toolchain, lakefile.toml and lake-manifest.json, and Python verification scripts. Exclude .lake/ and TeX build artifacts. Record the verified revision, build and axiom audit separately from static checks and finite experiments. Preserve verified sources byte for byte on import.

### Lightweight Lean Tools (08–11)
A numbered folder with `lean/` and no `paper/` uses only `README.md` and `lean/`. Include Lean sources, toolchain, Lake configuration and a `VerifyAll.lean` audit. Exclude `.lake/` artifacts. No manuscript, paper or numerical replay is required. The static gate rejects `sorry`, `admit`, `native_decide`, `Float` and custom `axiom` declarations. Compile remotely on `moark` without warnings and check every theorem with `#print axioms` against the allowlist `propext`, `Classical.choice`, `Quot.sound`.

### Full paper tools (01–07)
Paper-only folders require the following artifacts.
1. `README.md` — Bilingual (Chinese & English) documentation matching the official `math-repository-standard` template, with identical mathematical claims, quantifiers, assumptions, SOTA comparison, reproduction commands, and honest evidence classification (distinguishing paper proofs, deterministic numerical checks, and formal verification status).
2. `MANUSCRIPT.md` — Standalone pen-and-paper derivation notebook (纸笔推理手稿): full motivation, red-team dead ends, explicit parameter balancing, and line-by-line derivations readable with pen and paper alone.
3. `paper/main.tex` & `paper/main.pdf` — Self-contained AMS LaTeX preprint with `\author{OurGoldbachProofs}`, zero compilation errors, and explicit citation of every external theorem used.
4. `scripts/verify.py` & `scripts/verify.log` — Zero-flakiness deterministic verification script and byte-for-byte replayable output log.

## Integrity Rules
- Never claim Lean 4 formal verification or `#print axioms` unless actually compiled and checked in a reproducible Lean project.
- Never claim historical priority without explicitly scoping search date and database coverage.
- Always use `\author{OurGoldbachProofs}` in newly generated LaTeX manuscripts.
- State hypotheses explicitly and distinguish conditional reductions from proofs of their premises.
