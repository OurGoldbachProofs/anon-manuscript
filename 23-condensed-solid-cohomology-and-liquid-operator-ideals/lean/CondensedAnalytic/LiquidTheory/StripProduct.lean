import CondensedAnalytic.LiquidTheory.StripLimit

/-! The improved universal constant for the composition of two
half-nuclear Banach maps, with a single countable output series. -/
noncomputable section
open Filter Finset CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.Approx
open scoped Topology
namespace CondensedAnalytic.LiquidTheory.Price
open CondensedAnalytic.LiquidTheory.ProductIdeal
variable {p q r a b : ℝ} {u v x y : ℕ → ℝ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}
  {φ : ℕ → E →L[ℝ] ℝ} {s : ℕ → F} {ψ : ℕ → F →L[ℝ] ℝ} {t : ℕ → G}
variable [CompleteSpace F] [CompleteSpace G]

def region (P : ℕ → ℕ → Bool) : Set (ℕ × ℕ) := {z | P z.1 z.2}

omit [CompleteSpace F] in
lemma estimate_cut (ht : Summable (size ψ t)) (J : Set ℕ) :
    ‖cut (atoms ψ t) J‖ ≤ ∑' j, J.indicator (size ψ t) j := by
  have hh : Summable (atoms ψ t) := ht.of_norm_bounded fun i => (atom_norm _ _ _).le
  refine (hh.indicator J).hasSum.norm_le_of_bounded (ht.indicator J).hasSum fun j => ?_
  by_cases hj : j ∈ J
  · rw [Set.indicator_of_mem hj,Set.indicator_of_mem hj,atom_norm]
  rw [Set.indicator_of_notMem hj,Set.indicator_of_notMem hj,norm_zero]

omit [CompleteSpace F] in
lemma row (ht : Summable (size ψ t)) (P : ℕ → ℕ → Bool) (i : ℕ) :
    root (size φ (rowVec (region P) s (atoms ψ t)) i) ≤
      fullPrice (size φ s) (size ψ t) P i := by
  let Z := cut (atoms ψ t) (picked (P i))
  have h : ‖Z‖ ≤ ∑' j, (picked (P i)).indicator (size ψ t) j := estimate_cut ht _
  rw [fullPrice,← root_mul (size_nn _ _ _) ((norm_nonneg _).trans h)]
  apply root_mono (size_nn _ _ _)
  change ‖φ i‖ * ‖Z (s i)‖ ≤ ‖φ i‖ * ‖s i‖ * _
  rw [mul_assoc,mul_comm ‖s i‖]
  exact mul_le_mul_of_nonneg_left ((Z.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)

omit [CompleteSpace G] [NormedSpace ℝ G] in
lemma col (hs : Summable (size φ s)) (P : ℕ → ℕ → Bool) (j : ℕ) :
    root (size (colFun (region P) (atoms φ s) ψ) t j) ≤
      fullPrice (size ψ t) (size φ s) (swap P) j := by
  have he : column (region P) j = picked (swap P j) := by
    ext i; simp [column,region,picked,swap]
  let Z := cut (atoms φ s) (picked (swap P j))
  have h : ‖Z‖ ≤ ∑' i, (picked (swap P j)).indicator (size φ s) i := estimate_cut hs _
  rw [fullPrice,← root_mul (size_nn _ _ _) ((norm_nonneg _).trans h)]
  apply root_mono (size_nn _ _ _)
  rw [size,colFun,he,size,mul_right_comm ‖ψ j‖]
  exact mul_le_mul_of_nonneg_right (((ψ j).opNorm_comp_le Z).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (norm_nonneg _)

lemma capacity_cube (u : ℕ → ℝ) : (capacity u)^3 = magnitude (1/2) u := by
  rw [capacity,potential_cube (tsum_nonneg fun _ => Real.sqrt_nonneg _),magnitude,
    show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp_rw [Real.sqrt_eq_rpow]

theorem improved (hf : HasSum (atoms φ s) A) (hg : HasSum (atoms ψ t) D)
    (hs : Moment (size φ s) (1/2)) (ht : Moment (size ψ t) (1/2)) :
    ∃ (θ : ℕ → E →L[ℝ] ℝ) (z : ℕ → G), HasSum (atoms θ z) (D.comp A) ∧
      Moment (size θ z) (1/3) ∧ magnitude (1/3) (size θ z) ≤
        27/16 * magnitude (1/2) (size φ s) * magnitude (1/2) (size ψ t) := by
  have hu := sum_of_moment (p := 1/2) (by norm_num) (by norm_num) (size_nn φ s) hs
  have hv := sum_of_moment (p := 1/2) (by norm_num) (by norm_num) (size_nn ψ t) ht
  obtain ⟨P,hP⟩ := uniform (size_nn φ s) (size_nn ψ t) hs ht
  obtain ⟨hp,hq,he⟩ := full_bound (size_nn φ s) (size_nn ψ t) hu hv hP
    (x' := fun i => root (size φ (rowVec (region P) s (atoms ψ t)) i))
    (y' := fun i => root (size (colFun (region P) (atoms φ s) ψ) t i))
    (fun i => root_nn (size_nn ..)) (fun i => root_nn (size_nn ..)) (row hv P) (col hu P)
  obtain ⟨h₁,h₂⟩ := combine (r := 1/3) (partition (region P) hf hg hu hv) hp hq
  refine ⟨_,_,h₁,h₂.summable,?_⟩
  have hh := h₂.tsum_eq.trans_le he
  rw [magnitude,show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  refine (pow_le_pow_left₀ (tsum_nonneg fun i => Real.rpow_nonneg (size_nn ..) _) hh 3).trans_eq ?_
  rw [mul_pow,mul_pow,capacity_cube,capacity_cube,show K^3 = 27/16 from root_cube (by norm_num)]

end CondensedAnalytic.LiquidTheory.Price
