import ThinPrimeGoldbach.Community.GlueAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Top-level harvest entry module for Manuscript 18 (`ThinPrimeGoldbach`).

Because the 12 verbatim harvested files under `lean/Harvested/Conjectures/Goldbach/`
preserve byte-for-byte upstream SHA-256 digests and contain colliding public helper
names across two pairs (`MS18.dual`/`MS18.lower` and root-level `part2`/`part3`),
concrete harvested proofs are imported cleanly in two disjoint groups:
- `ThinPrimeGoldbach.Community.HarvestedGroupA` (5 tasks)
- `ThinPrimeGoldbach.Community.HarvestedGroupB` (2 tasks / 7 files)
-/
