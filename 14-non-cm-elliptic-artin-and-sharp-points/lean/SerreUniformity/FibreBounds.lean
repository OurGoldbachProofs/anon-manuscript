import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.FibreBounds

/-- Closed approximations contain every tuple that can still be extended
to the current length. This is a finite stage invariant. -/
structure Stage (X : Type*) where
  cutoff : ℕ
  allowed : ℕ → List X → Prop
  valid : ℕ → List X → Prop
  sound : ∀ m xs, cutoff ≤ m → valid m xs → allowed xs.length xs

theorem emptyStage {X : Type*} (s : Stage X) (h : ¬s.allowed 0 [])
    {m : ℕ} (hm : s.valid m []) : m < s.cutoff := by
  by_contra! hc
  exact h (s.sound m [] hc hm)

theorem discardFiniteFibre {m n c : ℕ} (hl : n + c + 1 ≤ m)
    (hf : m - n ≤ c) : False := by omega

theorem noLateComponent {r a i : ℕ} (gaps : Fin r → ℕ)
    (ha : a = r) (hi : ∀ j, i ≤ gaps j) (ht : ∑ j, gaps j ≤ a*i) :
    ∀ j, gaps j = i := by
  subst a
  intro j
  by_contra h
  have hh := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun _ : Fin r => i) (g := gaps) (fun k _ => hi k)
    ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hi j) (Ne.symm h)⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  exact (not_lt_of_ge ht) hh

/-- A pluricanonical section away from its zeros gives a lower bound.
Effective truncated Vojta is applied with a prescribed negative constant. -/
theorem excludeOpen {hK m hH loss disc : ℤ} (hm : 0 < m)
    (hsec : hH ≤ m*hK + loss) (hample : 0 ≤ hH)
    (hV : 2*m*hK ≤ 2*m*disc + hH - 2*m*(disc + loss.natAbs + 1)) : False := by
  have hh : loss ≤ (loss.natAbs : ℤ) := Int.le_natAbs
  nlinarith [(show 0 ≤ (loss.natAbs : ℤ) by omega), mul_nonneg (show 0 ≤ m-1 by omega)
    (show 0 ≤ (loss.natAbs : ℤ) by omega)]

/-- Every tagged fibre contains at most four choices of a graph. -/
theorem countGraphs {α β : Type*} [Fintype α] [Fintype β]
    (tags : α → β × Fin 4) (hs : Function.Injective tags)
    {u : ℕ} (hu : Fintype.card β ≤ u) : Fintype.card α ≤ 4*u := by
  have h := Fintype.card_le_of_injective tags hs
  rw [Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem nonsplitCount {p n u : ℕ} (hn : p+1 ≤ n+2) (hc : n ≤ 4*u) :
    p ≤ 4*u + 1 := by omega

theorem splitCount {p n u : ℕ} (hn : p ≤ n+3) (hc : n ≤ 4*u) :
    p ≤ 4*u + 3 := by omega

theorem splitSlope {R : Type*} [CommRing R] [IsDomain R] (u v x y : R)
    (hn : u*v = -1) (hne : u ≠ v) (hx : x ≠ 0)
    (he : y = u*x) : x^2 + y^2 ≠ 0 := by
  intro h
  rw [he] at h
  have hz : (u-v)*u*x^2 = 0 := by linear_combination h - x^2 * hn
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at hn
    exact neg_ne_zero.mpr one_ne_zero hn.symm
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hu) (pow_ne_zero _ hx) hz

/-- Distinct minima distinguish the binary polarizations used in the Borel case. -/
theorem reducedMinimum {a b c x y : ℤ} (ha : 0 < a) (hs : a ≤ c)
    (hb : -a ≤ 2*b ∧ 2*b ≤ a) (hne : x ≠ 0 ∨ y ≠ 0) :
    a ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  have hbase : 1 ≤ x^2 + y^2 := by
    rcases hne with hn | hn
    · have : x ≤ -1 ∨ 1 ≤ x := by omega
      rcases this with h | h <;> nlinarith [sq_nonneg y]
    · have : y ≤ -1 ∨ 1 ≤ y := by omega
      rcases this with h | h <;> nlinarith [sq_nonneg x]
  have hplus : 1 ≤ x^2 + y^2 + x*y := by nlinarith [sq_nonneg (x+y)]
  have hminus : 1 ≤ x^2 + y^2 - x*y := by nlinarith [sq_nonneg (x-y)]
  have hd := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg y)
  rcases le_total 0 (x*y) with hp | hp
  · nlinarith [mul_nonneg (show 0 ≤ 2*b+a by omega) hp,
      mul_le_mul_of_nonneg_left hminus ha.le]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a-2*b by omega) hp,
      mul_le_mul_of_nonneg_left hplus ha.le]

theorem formDeterminant {r s z p : ℤ} (h : r*s = z^2+p) :
    r*s - z^2 = p := by omega

theorem shortSplitPrimes {p k u : ℕ} (hk : k = u+1)
    (hprimes : k+1 ≤ p) (hforms : p-1 ≤ u) : False := by omega

/-- The two terms in the least-prime bound each fit in half the fourth root. -/
theorem fourthRootBudget {p x y : ℕ} (hx : (2*x)^4 < p)
    (hy : (2*y)^4 < p) : ((x+y)^2)^2 < p := by
  rw [← pow_mul]
  rcases le_total x y with h | h
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 4) hy
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 4) hx

end SerreUniformity.FibreBounds

#print axioms SerreUniformity.FibreBounds.emptyStage
#print axioms SerreUniformity.FibreBounds.discardFiniteFibre
#print axioms SerreUniformity.FibreBounds.noLateComponent
#print axioms SerreUniformity.FibreBounds.excludeOpen
#print axioms SerreUniformity.FibreBounds.countGraphs
#print axioms SerreUniformity.FibreBounds.nonsplitCount
#print axioms SerreUniformity.FibreBounds.splitCount
#print axioms SerreUniformity.FibreBounds.splitSlope
#print axioms SerreUniformity.FibreBounds.reducedMinimum
#print axioms SerreUniformity.FibreBounds.formDeterminant
#print axioms SerreUniformity.FibreBounds.shortSplitPrimes
#print axioms SerreUniformity.FibreBounds.fourthRootBudget
