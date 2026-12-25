import CondensedAnalytic.LiquidTheory.Auerbach
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finite rank with the cardinal invariant, so rank zero cannot be
confused with the finrank of an infinite-dimensional range. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Low (T : E →L[ℝ] F) (n : ℕ) := T.toLinearMap.rank ≤ n

variable {S T : E →L[ℝ] F} {m n : ℕ}

theorem low_zero (n : ℕ) : Low (0 : E →L[ℝ] F) n := by
  change (0 : E →ₗ[ℝ] F).rank ≤ _
  rw [LinearMap.rank_zero]
  exact bot_le

theorem Low.eq_zero (h : Low T 0) : T = 0 := by
  have he : Module.rank ℝ T.toLinearMap.range = 0 :=
    le_antisymm (h.trans Nat.cast_zero.le) bot_le
  have hh := LinearMap.range_eq_bot.mp (Submodule.rank_eq_zero.mp he)
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hh x

theorem Low.mono (h : Low T n) (he : n ≤ m) : Low T m := h.trans (Nat.cast_le.mpr he)

theorem Low.add (h : Low T n) (k : Low S m) : Low (T+S) (n+m) := by
  unfold Low
  rw [Nat.cast_add]
  exact (LinearMap.rank_add_le T.toLinearMap S.toLinearMap).trans (add_le_add h k)

theorem Low.neg (h : Low S m) : Low (-S) m := by
  change Module.rank ℝ (-S.toLinearMap).range ≤ _
  rw [LinearMap.range_neg]
  exact h

theorem Low.sub (h : Low T n) (k : Low S m) : Low (T-S) (n+m) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Low.finite (h : Low T n) : FiniteDimensional ℝ T.toLinearMap.range := by
  obtain ⟨d,hd⟩ := Cardinal.lt_aleph0.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
  exact Module.finite_of_rank_eq_nat hd

def size (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (i : ℕ) := ‖φ i‖ * ‖y i‖

def atoms (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (i : ℕ) := (φ i).smulRight (y i)

omit [NormedSpace ℝ F] in
lemma size_nn (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (i : ℕ) : 0 ≤ size φ y i :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma atom_norm (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (i : ℕ) :
    ‖atoms φ y i‖ = size φ y i := ContinuousLinearMap.norm_smulRight_apply _ _

theorem low_sum (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (s : Finset ℕ) :
    Low (∑ i ∈ s, atoms φ y i) s.card := by
  classical
  have h : (∑ i ∈ s, atoms φ y i).toLinearMap.range ≤ Submodule.span ℝ (s.image y : Set F) := by
    rintro _ ⟨v,rfl⟩
    rw [ContinuousLinearMap.coe_coe, _root_.sum_apply]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem y hi))
  exact ((Submodule.rank_mono h).trans (rank_span_finset_le _)).trans
    (Nat.cast_le.mpr Finset.card_image_le)

def padded {M : Type} [Zero M] (w : Fin m → M) (j : ℕ) :=
  if h : j < m then w ⟨j,h⟩ else 0

@[simp] lemma padded_val {M : Type} [Zero M] (w : Fin m → M) (j : Fin m) :
    padded w j.val = w j := dite_eq_left j.isLt

lemma padded_zero {M : Type} [Zero M] (w : Fin m → M) {j : ℕ} (hj : m ≤ j) :
    padded w j = 0 := dite_eq_right (not_lt.mpr hj)

theorem pad_sum (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → F) :
    HasSum (atoms (padded a) (padded b)) (∑ i, (a i).smulRight (b i)) := by
  have he (i : ℕ) (h : i ∉ Set.range (Fin.val : Fin m → ℕ)) :
      atoms (padded a) (padded b) i = 0 := by
    have hi : m ≤ i := le_of_not_gt fun e => h ⟨⟨i,e⟩,rfl⟩
    ext v
    simp [atoms, padded_zero b hi]
  apply (Fin.val_injective.hasSum_iff he).mp
  simpa only [Function.comp_def, atoms, padded_val] using
    (hasSum_fintype fun i => (a i).smulRight (b i))

theorem Low.split (h : Low T n) :
    ∃ (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F), HasSum (atoms φ y) T ∧
      (∀ i, size φ y i ≤ ‖T‖) ∧ (∀ i, n ≤ i → size φ y i = 0) := by
  let V := T.toLinearMap.range
  let : FiniteDimensional ℝ V := h.finite
  let d := finrank ℝ V
  have hd : d ≤ n := finrank_le_of_rank_le h
  obtain ⟨b,bv,bc⟩ := auerbach V
  let p := fun i => (b.coord i).toContinuousLinearMap.comp T.rangeRestrict
  let y := fun i => (b i : F)
  have he : (∑ i, (p i).smulRight (y i)) = T := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.sum_apply]
    have hx := congrArg V.subtype (b.sum_repr (T.rangeRestrict x))
    rw [map_sum] at hx
    exact hx
  have hr : ‖T.rangeRestrict‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => T.le_opNorm x)
  refine ⟨padded p,padded y,he ▸ pad_sum p y,fun i => ?_,fun i hi => ?_⟩
  · by_cases hi : i < d
    · let j : Fin d := ⟨i,hi⟩
      change size (padded p) (padded y) j.val ≤ _
      rw [size,padded_val,padded_val]
      have hp : ‖p j‖ ≤ ‖T‖ := ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (bc j) hr (norm_nonneg _) zero_le_one)).trans (one_mul _).le
      exact (mul_le_of_le_one_right (norm_nonneg _) (bv j)).trans hp
    simp only [size,padded_zero y (le_of_not_gt hi),norm_zero,mul_zero,norm_nonneg]
  · simp only [size,padded_zero y (hd.trans hi),norm_zero,mul_zero]

end CondensedAnalytic.LiquidTheory.Approx
