module
public import InterlacingAndEntropy.EntropyMixedFinite
public import InterlacingAndEntropy.MatchingSelectionLaw

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped ComplexOrder
variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]

def sample (v : E → Ω → V → ℂ) (f : E → Ω) : Matrix V V ℂ :=
  ∑ j, vecMulVec (v j (f j)) (star (v j (f j)))

def meanList (w : E → Ω → ℝ) (v : E → Ω → V → ℂ) :=
  let e := (Fintype.equivFin E).symm
  List.ofFn fun i => mean (fun k => (w (e i) k : ℂ)) (v (e i))

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype Ω] in
theorem sample_psd (v : E → Ω → V → ℂ) (f : E → Ω) :
    (sample v f).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _

theorem sample_stable (v : E → Ω → V → ℂ) :
    Matching.StableFamily (fun f => (sample v f).charpoly) := by
  intro w hw z hz
  simpa only [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal,
    sample] using expectation_ne w v hw.1 hw.2 (above_scalar z hz)

omit [DecidableEq E] [Fintype Ω] in
theorem sample_real (v : E → Ω → V → ℂ) :
    Matching.ConjugateFamily (fun f => (sample v f).charpoly) := by
  intro f z
  simp only [Matrix.eval_charpoly, Matrix.scalar_apply]
  change star _ = (diagonal (fun _ => star z) - sample v f).det
  rw [← det_conjTranspose, conjTranspose_sub, diagonal_conjTranspose,
    (sample_psd v f).isHermitian.eq]
  rfl

theorem mean_affine (v : E → Ω → V → ℂ) {w : E → Ω → ℝ} (hw : Matching.Law w)
    (z : ℂ) :
    (Matching.mixture (fun f => (sample v f).charpoly) w).eval z =
      mixed (meanList w v) (z • (1 : Matrix V V ℂ)) := by
  rw [Matching.eval_mixture]
  symm
  simpa only [meanList, sample, Matrix.eval_charpoly, Matrix.scalar_apply,
    Matrix.smul_one_eq_diagonal] using expectation_formula (Fintype.equivFin E).symm
      (fun j i => (w j i : ℂ)) v (fun j => by rw [← Complex.ofReal_sum, hw.2, Complex.ofReal_one])
      (z • (1 : Matrix V V ℂ))

theorem mean_split (v : E → Ω → V → ℂ) {w : E → Ω → ℝ} (hw : Matching.Law w) :
    Matching.RealSplit (Matching.mixture (fun f => (sample v f).charpoly) w) :=
  Matching.mixture_split _ _ hw (sample_stable v) (sample_real v)

/-- The assignment has strictly positive probability, even when atoms of weight zero occur. -/
theorem sample_select [DecidableEq Ω] (v : E → Ω → V → ℂ) {w : E → Ω → ℝ}
    (hw : Matching.Law w) (c : ℝ)
    (h : ∀ t : ℝ, c < t → mixed (meanList w v) ((t : ℂ) • (1 : Matrix V V ℂ)) ≠ 0) :
    ∃ f, (∀ e, 0 < w e (f e)) ∧ Matching.Cap (sample v f).charpoly c := by
  refine Matching.independent (fun f => (sample v f).charpoly) hw
    (fun _ => charpoly_monic _) (fun _ => charpoly_natDegree_eq_dim _)
    (sample_stable v) (sample_real v) ?_
  intro z hz
  have he : (z.re : ℂ) = z := Complex.ext rfl (mean_split v hw _ hz).symm
  by_contra! hlt
  apply h z.re hlt
  rw [he, ← mean_affine v hw]
  exact hz

end InterlacingAndEntropy.Mixed
