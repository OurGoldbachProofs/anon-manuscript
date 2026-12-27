module
public import EffectiveRothLehmerAndPisot.RothLehmerInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real

lemma two_minima {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (h : a = 1 ∨ b = 1) : min 1 (a / b) * min 1 (b / a) = a * b := by
  rcases h with rfl | rfl
  · rw [min_eq_left ((one_le_div hb).mpr hb'), div_one, min_eq_right hb']
  · rw [min_eq_left ((one_le_div ha).mpr ha'), div_one, min_eq_right ha']

theorem ridout_at_prime {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q)
    (l : ℕ) [h : Fact l.Prime] :
    min 1 (padicNorm l ((p : ℚ) / q)) * min 1 (padicNorm l ((q : ℚ) / p)) =
      padicNorm l p * padicNorm l q := by
  rw [padicNorm.div, padicNorm.div]
  have pos (x : ℤ) (hx : x ≠ 0) : 0 < padicNorm l x :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero (by exact_mod_cast hx)).symm
  apply two_minima (pos _ hp) (pos _ hq) (padicNorm.of_int p) (padicNorm.of_int q)
  by_cases hl : (l : ℤ) ∣ p
  · have hn : ¬ (l : ℤ) ∣ q :=
      fun hq' => (Nat.prime_iff_prime_int.mp h.out).not_isUnit (hc.isUnit_of_dvd' hl hq')
    exact Or.inr ((padicNorm.int_eq_one_iff q).mpr hn)
  · exact Or.inl ((padicNorm.int_eq_one_iff p).mpr hl)

noncomputable def finiteFactor (S : Finset ℕ) (p q : ℤ) : ℚ :=
  ∏ l ∈ S, padicNorm l p * padicNorm l q

theorem ridout_product {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q)
    (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) :
    (∏ l ∈ S, min 1 (padicNorm l ((p : ℚ) / q)) * min 1 (padicNorm l ((q : ℚ) / p))) =
    finiteFactor S p q := by
  apply Finset.prod_congr rfl
  intro l hl
  have : Fact l.Prime := ⟨hS l hl⟩
  exact ridout_at_prime hp hq hc l

theorem zero_numerator (S : Finset ℕ) (hS : S.Nonempty) : finiteFactor S 0 1 = 0 := by
  obtain ⟨l, hl⟩ := hS
  exact Finset.prod_eq_zero hl (by simp)

noncomputable def exceptionCost {d : ℕ} {η : ℝ} (D : MarkedLine d η) : ℝ :=
  D.cost + d * ∑ x ∈ D.exceptionSet, D.height x

lemma line_bound {d : ℕ} {η : ℝ} (D : MarkedLine d η)
    (hh : ∀ x, 0 ≤ D.height x) (he : 0 ≤ η) {x : ℚ}
    (hn : 0 ≤ D.truncated x) :
    d * D.height x ≤ D.truncated x + η * D.height x + exceptionCost D := by
  unfold exceptionCost
  by_cases hx : x ∈ D.exceptionSet
  · have h := Finset.single_le_sum (f := D.height) (fun y _ => hh y) hx
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d : (0:ℝ) ≤ d),
      hn, mul_nonneg he (hh x), Nat.cast_nonneg (α := ℝ) D.cost]
  · exact (D.estimate x hx).trans (by
      have : 0 ≤ ∑ y ∈ D.exceptionSet, D.height y := Finset.sum_nonneg fun y _ => hh y
      exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))

theorem proximity_defect {d : ℕ} {η : ℝ} (D : MarkedLine d η)
    (hh : ∀ x, 0 ≤ D.height x) (he : 0 ≤ η) {x : ℚ}
    (hn : 0 ≤ D.truncated x) :
    (d + 2 : ℝ) * D.height x - D.full x ≤
      (2 + η) * D.height x + exceptionCost D + (D.truncated x - D.full x) := by
  linarith only [line_bound D hh he hn]

theorem ridout_lower {d : ℕ} {η : ℝ} (D : MarkedLine d η)
    (hh : ∀ x, 0 ≤ D.height x) (he : 0 ≤ η) {x : ℚ} (hx : x ≠ 0)
    (hn : 0 ≤ D.truncated x) {H V B : ℝ} (hH : 0 < H) (hhx : D.height x = log H)
    (hV : 0 < V) (localBound : -log V ≤ (d + 2 : ℝ) * D.height x - D.full x + B) :
    exp (-(exceptionCost D + B)) * H ^ (-(2 + η)) ≤ V := by
  rw [Real.rpow_def_of_pos hH, ← exp_add, ← le_log_iff_exp_le hV, ← hhx]
  linarith only [localBound, proximity_defect D hh he hn, D.truncates x hx]

theorem remove_height {H q A c E κ : ℝ} (hH : 0 < H) (hq : 1 ≤ q) (hA : 0 < A)
    (hc : 0 < c) (hk : 0 < κ) (near : E < 1 → H ≤ A * q)
    (low : c * H ^ (-κ) ≤ E) :
    min 1 (c * A ^ (-κ)) * q ^ (-κ) ≤ E := by
  rcases lt_or_ge E 1 with h | h
  · calc
      _ ≤ c * A ^ (-κ) * q ^ (-κ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * (A * q) ^ (-κ) := by rw [mul_assoc, mul_rpow hA.le (by linarith)]
      _ ≤ c * H ^ (-κ) := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hH (near h) (neg_nonpos.mpr hk.le)) hc.le
      _ ≤ E := low
  · have ht : q ^ (-κ) ≤ 1 := by simpa using
      rpow_le_rpow_of_exponent_le hq (show -κ ≤ 0 by linarith)
    exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (ht.trans h)

#print axioms two_minima
#print axioms ridout_at_prime
#print axioms ridout_product
#print axioms zero_numerator
#print axioms line_bound
#print axioms proximity_defect
#print axioms ridout_lower
#print axioms remove_height

end EffectiveRothLehmerAndPisot
