module
public import EffectiveRothLehmerAndPisot.UnitDisk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real Polynomial
open scoped goldenRatio

lemma weighted_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v = 1) :
    log u + φ * log v + (2 + φ) * log φ ≤ 0 := by
  have hp := goldenRatio_pos
  have a := log_le_sub_one_of_pos (show 0 < φ ^ 2 * u by positivity)
  have b := log_le_sub_one_of_pos (mul_pos hp hv)
  rw [log_mul (by positivity) hu.ne', log_pow] at a
  rw [log_mul hp.ne' hv.ne'] at b
  push_cast at a
  linear_combination a + φ * b + φ ^ 2 * hs + goldenRatio_sq

lemma split_mass (x : ℝ) :
    |x| ^ 2 / max 1 |x| ^ 4 + (|1-x| * |-1-x|) / max 1 |x| ^ 2 = 1 := by
  rw [← abs_mul, show (1-x)*(-1-x) = |x|^2-1 by rw [sq_abs]; ring]
  rcases le_total |x| 1 with h | h
  · rw [max_eq_left h, abs_of_nonpos (show |x|^2-1 ≤ 0 by nlinarith [abs_nonneg x])]
    ring
  · rw [max_eq_right h, abs_of_nonneg (show 0 ≤ |x|^2-1 by nlinarith)]
    have hx : 0 < |x| := by linarith
    field_simp
    ring

lemma schinzel_local {x : ℝ} (h₀ : x ≠ 0) (h₁ : 1-x ≠ 0) (h₂ : -1-x ≠ 0) :
    (2 + φ) * log φ + 2 * log |x| + φ * (log |1-x| + log |-1-x|) ≤
    (4 + 2 * φ) * log (max 1 |x|) := by
  have h : 0 < max 1 |x| := lt_max_of_lt_left zero_lt_one
  have e := weighted_tangent (by positivity) (by positivity) (split_mass x)
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at e
  push_cast at e
  linarith only [e]

noncomputable def diskProduct (s : Multiset ℂ) : ℝ :=
  (s.map fun z => max 1 ‖z‖).prod

noncomputable def diffProduct (s : Multiset ℂ) (t : ℂ) : ℂ :=
  (s.map fun z => t-z).prod

lemma diskProduct_pos (s : Multiset ℂ) : 0 < diskProduct s := by
  unfold diskProduct
  exact Multiset.prod_pos (by simp)

lemma sum_tangent (s : Multiset ℂ) (hr : ∀ z ∈ s, ∃ x : ℝ, z = x)
    (h₀ : diffProduct s 0 ≠ 0) (h₁ : diffProduct s 1 ≠ 0) (h₂ : diffProduct s (-1) ≠ 0) :
    (s.card : ℝ) * ((2 + φ) * log φ) + 2 * log ‖diffProduct s 0‖ +
      φ * (log ‖diffProduct s 1‖ + log ‖diffProduct s (-1)‖) ≤
    (4 + 2 * φ) * log (diskProduct s) := by
  induction s using Multiset.induction_on with
  | empty => simp [diffProduct, diskProduct]
  | @cons z s ih =>
    obtain ⟨x, rfl⟩ := hr z (Multiset.mem_cons_self ..)
    have hs : ∀ z ∈ s, ∃ x : ℝ, z = x := fun y hy => hr y (Multiset.mem_cons_of_mem hy)
    have recD (t : ℂ) : diffProduct (↑x ::ₘ s) t = (t - ↑x) * diffProduct s t := by
      simp [diffProduct]
    have recM : diskProduct (↑x ::ₘ s) = max 1 |x| * diskProduct s := by
      simp [diskProduct]
    rw [recD, mul_ne_zero_iff] at h₀ h₁ h₂
    have e := ih hs h₀.2 h₁.2 h₂.2
    have hx : x ≠ 0 := by simpa using h₀.1
    have hx1 : 1 - x ≠ 0 := by exact_mod_cast h₁.1
    have hx2 : -1 - x ≠ 0 := by exact_mod_cast h₂.1
    have eqn (t : ℂ) (h : t - x ≠ 0) (hs' : diffProduct s t ≠ 0) :
        log ‖diffProduct (↑x ::ₘ s) t‖ = log ‖t - ↑x‖ + log ‖diffProduct s t‖ := by
      rw [recD, norm_mul, log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr hs')]
    rw [eqn _ h₀.1 h₀.2, eqn _ h₁.1 h₁.2, eqn _ h₂.1 h₂.2, recM,
      log_mul (by positivity) (diskProduct_pos s).ne', Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      show (1:ℂ) - x = ↑(1-x:ℝ) by simp, show (-1:ℂ) - x = ↑(-1-x:ℝ) by simp,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith only [e, schinzel_local hx hx1 hx2]

lemma diffProduct_int {P : ℤ[X]} (hm : P.Monic) (t : ℤ) (ht : P.eval t ≠ 0) :
    1 ≤ ‖diffProduct (P.aroots ℂ) t‖ := by
  let f := algebraMap ℤ ℂ
  have he : diffProduct (P.aroots ℂ) t = f (P.eval t) := by
    rw [← eval_map_apply, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hm.map f)]
    rfl
  rw [he]
  change 1 ≤ ‖((P.eval t : ℤ) : ℂ)‖
  norm_cast
  exact Int.one_le_abs ht

theorem schinzel {z : ℂ} (hi : IsIntegral ℤ z)
    (h₀ : z ≠ 0) (h₁ : z ≠ 1) (h₂ : z ≠ -1)
    (hr : ∀ w ∈ (minpoly ℤ z).aroots ℂ, ∃ x : ℝ, w = x) :
    φ ^ (((minpoly ℤ z).natDegree : ℝ) / 2) ≤ measureOf z := by
  let P := minpoly ℤ z
  let s := P.aroots ℂ
  have hm := minpoly.monic hi
  have bound (t : ℤ) (ht : z ≠ (t : ℂ)) : 1 ≤ ‖diffProduct s t‖ :=
    diffProduct_int hm t (avoid_integer_root hi t ht)
  have b₀ : 1 ≤ ‖diffProduct s 0‖ := by simpa using bound 0 (by simpa)
  have b₁ : 1 ≤ ‖diffProduct s 1‖ := by simpa using bound 1 (by simpa)
  have b₂ : 1 ≤ ‖diffProduct s (-1)‖ := by simpa using bound (-1) (by simpa)
  have nz (a : ℂ) (ha : 1 ≤ ‖a‖) : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ha)
  have e := sum_tangent s hr (nz _ b₀) (nz _ b₁) (nz _ b₂)
  have deg : P.natDegree = s.card := (hm.natDegree_map (algebraMap ℤ ℂ)).symm.trans
    (IsAlgClosed.splits _).natDegree_eq_card_roots
  have val : measureOf z = diskProduct s := by
    rw [measureOf, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (hm.map _).leadingCoeff, norm_one, one_mul]
    rfl
  have hp := goldenRatio_pos
  rw [val, ← log_le_log_iff (by positivity) (diskProduct_pos s), log_rpow hp, deg]
  apply le_of_mul_le_mul_left _ (show 0 < 4 + 2 * φ by positivity)
  linarith only [e, log_nonneg b₀,
    mul_nonneg hp.le (add_nonneg (log_nonneg b₁) (log_nonneg b₂))]

#print axioms weighted_tangent
#print axioms split_mass
#print axioms schinzel_local
#print axioms diskProduct_pos
#print axioms sum_tangent
#print axioms diffProduct_int
#print axioms schinzel

end EffectiveRothLehmerAndPisot
