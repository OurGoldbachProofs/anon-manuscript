# Repository Maintenance Guidelines (`OurGoldbachProofs/anon-manuscript`)

This repository archives flagship number theory & arithmetic geometry manuscripts, pen-and-paper derivation notebooks (`MANUSCRIPT.md`), journal-ready LaTeX preprints (`paper/main.tex` / `paper/main.pdf`), Lean 4.36.0 formalizations (`lean/`), community-ready pure-Mathlib lemma interfaces (`community_tasks/`), and deterministic verification scripts (`scripts/verify.py` / `scripts/verify.log`).

## Organization Standard
All subfolders, READMEs, papers, citations, and evidence records in this repository MUST adhere to the official organization publication standard:
- **[OurGoldbachProofs / math-repository-standard](https://github.com/OurGoldbachProofs/math-repository-standard)**

## Thematic Directory Layout & In-Place Consolidation
To keep the repository clean and prevent fragmentation across waves:
- **Repository Root (`S / S-` Flagship Pillars ONLY)**: `00` (All-Scales EPS & Binary Elliott foundation), `12` (Fouvry–Iwaniec BV & Artin), `13` (General Skolem & LRS), `14` (Non-CM Elliptic Artin), `15` (Uniform Torsion / Merel), `16` (Beal Conjecture & GFE), `17` (Small-$`q`$ $`\mathbb{F}_q[T]`$ Twin Primes & Goldbach), `18` (Thin-Prime, Fixed-$`q`$ & Ultra-Sparse Goldbach), plus genuinely brand-new S-tier topics (`19+`).
- **`elliott-extensions/` (`01–07`)**: Companion manuscripts extending `00` along $`\mathrm{GL}(2)`$ automorphic (`01`, `06`), higher-order $`U^s`$/nonlinear polynomial (`02`, `07`), and short-interval/number-field/Gaussian (`03`, `04`, `05`) axes.
- **`conditional-reductions/` (`11`)**: Conditional complexity-to-sieve Lean 4.36.0 reductions.
- **`intermediate-lemmas/` (`08–10`)**: Archived local structural Lean 4.36.0 lemmas.
- **In-Place Topic Consolidation Rule**: Subsequent breakthroughs on an existing problem MUST be appended/upgraded **in place** inside its existing canonical folder and matching standalone repository (e.g., all Beal waves into `16` + `beal-darmon-witt2-closures`; all Merel dimensions into `15` + `abelian-surface-uniform-torsion`; all LRS/Skolem waves into `13` + `general-skolem-decidability`; all FI BV upgrades into `12` + `fouvry-iwaniec-bv-and-artin`). Only genuinely new problems receive a new top-level numbered folder.

## Mandatory Per-Tool Layout
### Combined Paper + Lean 4.36.0 Core Chain (`P+L`, e.g., `00` and Lean-first flagships)
Include a bilingual `README.md`, signed preprint (`paper/main.tex` & `paper/main.pdf` with `\author{OurGoldbachProofs}`), complete Lean 4.36.0 sources under `lean/` with `VerifyAll.lean`, root-level `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`, deterministic Python scripts under `scripts/`, and (when external/deep classical inputs are left as typed interfaces) standalone pure-Mathlib task templates under `community_tasks/` (`import Mathlib` only, zero `open`, signatures matching the main assembly theorem verbatim). Exclude `.lake/` and TeX build artifacts. Zero `sorry`, `admit`, `native_decide`, `Float`, or custom `axiom` declarations inside `lean/`.

### Paper-Only Flagships (`12–18`, `elliott-extensions/01–07`)
1. `README.md` — Bilingual (Chinese & English) documentation matching `math-repository-standard`, recording exact SHA-256 of `scripts/verify.log`, passing `check_github_math_md.py` (`raw_$=0, raw_tex=0`).
2. `MANUSCRIPT.md` — Standalone pen-and-paper derivation notebook (`>= 4000` chars).
3. `paper/main.tex` & `paper/main.pdf` — Self-contained AMS LaTeX preprint with `\author{OurGoldbachProofs}` and zero stray build artifacts.
4. `scripts/verify.py` & `scripts/verify.log` — Pure-stdlib deterministic verification script and byte-for-byte replayable log.

### Lightweight Lean Tools (`intermediate-lemmas/08–10`, `conditional-reductions/11`)
Require `README.md` and `lean/` (plus toolchain/Lake config & `VerifyAll.lean`, excluding `.lake/`), passing the strict zero-`sorry`/zero-`axiom` static gate and `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.

## Integrity & Hygiene Rules
- Never claim Lean 4 formal verification or `#print axioms` unless actually compiled and checked in a reproducible Lean project.
- Treat proved theorems (Dirichlet GRH, Dedekind ERH, Weil RH, OpenAI Dec-12 `382`–`384`) as ordinary proved theorems; do not advertise avoiding them as a feature.
- Never commit absolute local home or volume paths, `__pycache__/`, `.lake/`, or stray TeX auxiliary files.
- Never leak development-environment details in `README.md`, `MANUSCRIPT.md`, or `paper/*.tex`: no internal hostnames, CPU/GPU/OS specs, remote-server paths, exact host-specific patch versions, or internal agent/orchestration names. Keep public docs strictly focused on reproducible standard commands and pinned Lean/Mathlib revisions.
- Follow the `neroli-scientific-writing` manuscript standard for all newly drafted or substantively revised papers: concise abstract ($\le 5$ short sentences), `\tableofcontents` after abstract, relevant mathematical figure and body-numbered theorem restatements in the introduction, unnamed headings on own theorems/lemmas/definitions (reserve `[...]` for external attribution), definitions outside result statements with `:=`, concrete worked calculation after the main theorem, zero defensive prose, zero `\boxed`, explicit `\displaystyle\lim`, and precise Lean formalisation disclosure.
- Always use `\author{OurGoldbachProofs}` in `anon-manuscript` manuscripts (`\author{Anon.}` in standalone S-tier public repositories).
