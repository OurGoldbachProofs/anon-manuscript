import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.PastSixth.Factorization

/-- At each prefix the square of the next prime fits in the unused level. -/
def Fits (D : ℝ) : List ℕ → Prop
  | [] => True
  | n :: ns => 0 < n ∧ (n : ℝ)^2 ≤ D ∧ Fits (D/n) ns

def DividesBox (n : ℕ) (U V : ℝ) : Prop :=
  ∃ r s : ℕ, r*s = n ∧ (r : ℝ) ≤ U ∧ (s : ℝ) ≤ V

def AllSplits (n : ℕ) (D : ℝ) : Prop :=
  ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → U*V = D → DividesBox n U V

theorem exchange (n : ℕ) (U V : ℝ) :
    DividesBox n U V → DividesBox n V U := by
  rintro ⟨r,s,h,h₁,h₂⟩
  exact ⟨s,r, (Nat.mul_comm _ _).trans h,h₂,h₁⟩

theorem attach_left {n p : ℕ} {U V : ℝ} (hp : 0 < p)
    (h : DividesBox n (U/p) V) : DividesBox (p*n) U V := by
  obtain ⟨r,s,e,f,g⟩ := h
  refine ⟨p*r,s,by rw [Nat.mul_assoc, e],?_,g⟩
  rw [Nat.cast_mul, mul_comm]
  exact (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)).mp f

theorem attach {n p : ℕ} {D : ℝ} (hp : 0 < p)
    (h : AllSplits n (D/p)) (bound : (p : ℝ)^2 ≤ D) :
    AllSplits (p*n) D := by
  intro U V hu hv huv
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  by_cases e : (p : ℝ) ≤ U
  · apply attach_left hp
    exact h _ _ ((one_le_div pp).mpr e) hv (by rw [div_mul_eq_mul_div, huv])
  have e' : (p : ℝ) ≤ V := by
    by_contra! bad
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge e) (by linarith : 0 < V)
    nlinarith only [hlt, mul_lt_mul_of_pos_left bad pp, bound, huv]
  apply exchange
  apply attach_left hp
  exact h _ _ ((one_le_div pp).mpr e') hu (by rw [div_mul_eq_mul_div, mul_comm V, huv])

theorem fits_support {l : List ℕ} {D : ℝ} (h : Fits D l) : AllSplits l.prod D := by
  induction l generalizing D with
  | nil =>
    intro U V hu hv _
    exact ⟨1,1,rfl,by simpa using hu,by simpa using hv⟩
  | cons p l ih =>
    rw [Fits] at h
    exact attach h.1 (ih h.2.2) h.2.1

theorem odd_to_next {M p q D : ℝ} (hm : 0 ≤ M) (hq : 0 ≤ q) (hp : q ≤ p)
    (cube : M*p^3 ≤ D) : M*p*q^2 ≤ D := by
  have e := pow_le_pow_left₀ hq hp 2
  nlinarith only [cube, mul_le_mul_of_nonneg_left e (mul_nonneg hm (hq.trans hp))]

theorem at_index {M p D : ℝ} (hm : 0 ≤ M) (hp : 1 ≤ p)
    (cube : M*p^3 ≤ D) : M*p^2 ≤ D := by
  have e : 0 ≤ M*p^2 := mul_nonneg hm (sq_nonneg _)
  nlinarith only [cube, mul_nonneg e (sub_nonneg.mpr hp)]

theorem weighted_support {a b : ℕ → ℝ} {m n : ℕ} {U V : ℝ}
    (ha : ∀ k : ℕ, a k ≠ 0 → (k : ℝ) ≤ U)
    (hb : ∀ k : ℕ, b k ≠ 0 → (k : ℝ) ≤ V)
    (h : ∑ d ∈ n.divisors, a d * b (n/d) ≠ 0) (e : m = n) :
    DividesBox m U V := by
  subst m
  obtain ⟨d,hd,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨d,n/d,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
    ha _ (left_ne_zero_of_mul hn), hb _ (right_ne_zero_of_mul hn)⟩

end ThinPrimeBV.PastSixth.Factorization
