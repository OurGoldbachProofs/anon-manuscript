import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.BoundaryDichotomy

/-- A singular branch could have large contact order. Approximation
by graphs to all orders forces its value semigroup into multiples of r. -/
theorem primitiveOrder {r : ℕ} (ord : ℕ → ℕ)
    (primitive : ∃ i j, ord i = ord j + 1)
    (graph : ∀ i L, ∃ b, r ∣ b ∧ (L ≤ ord i ∨ ord i = b)) : r = 1 := by
  have h (i : ℕ) : r ∣ ord i := by
    obtain ⟨b,hb,hc⟩ := graph i (ord i+1)
    exact (hc.resolve_left (by omega)) ▸ hb
  obtain ⟨i,j,he⟩ := primitive
  have hd := Nat.dvd_sub (h i) (h j)
  rw [he,Nat.add_sub_cancel_left] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem graphPrecision {q : ℕ} (hq : 2 ≤ q) (a : ℕ → ℕ) (init : 1 ≤ a 0)
    (step : ∀ i, q*a i ≤ a (i+1)) (n : ℕ) : n+1 ≤ a n := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have h := (Nat.mul_le_mul_right (a n) hq).trans (step n)
    omega

theorem markedRH {q t g : ℕ} (hq : 1 < q) (ht : 0 < t)
    (rh : (t+2*g)*(q-1) ≤ 2*(q-1)) : g = 0 ∧ t ≤ 2 := by
  have h := Nat.le_of_mul_le_mul_right rh (by omega : 0 < q-1)
  omega

theorem complement {q e n t g : ℕ} (hq : 1 < q) (he : 3 ≤ e) (hn : 1 ≤ n)
    (rh : (t+2*g)*(q-1) ≤ 2*(q-1))
    (mult : Fin t → ℕ) (simple : ∀ i, mult i = 1)
    (bez : e*n = ∑ i, mult i) : False := by
  simp only [simple, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_id] at bez
  have h := Nat.mul_le_mul he hn
  have ht := (markedRH hq (by omega : 0 < t) rh).2
  omega

theorem noHigherGenus {e d : ℕ} (he : 4 ≤ e) (hd : 1 < d)
    (rh : d*(e*(e-3)) ≤ e*(e-3)) : False := by
  have hp := Nat.mul_pos (by omega : 0 < e) (by omega : 0 < e-3)
  have h := (Nat.mul_lt_mul_right hp).mpr hd
  rw [one_mul] at h
  exact (not_lt_of_ge rh) h

def norm (a b : ℤ) := a^2-a*b+b^2

theorem normProduct (a b c d : ℤ) :
    norm (a*c-b*d) (a*d+b*c-b*d) = norm a b * norm c d := by
  unfold norm
  ring

theorem chooseSign {a b : ℤ} (large : 3 ≤ norm a b) :
    3 < norm (a-1) b ∨ 3 < norm (-a-1) (-b) := by
  unfold norm at *
  by_cases h : 2*a ≤ b
  · left
    linarith only [large,h]
  · right
    linarith only [large,h]

theorem labelExists {X : Type*} (fixed special : Finset X)
    (big : 3 < fixed.card) (small : special.card ≤ 3) :
    ∃ t ∈ fixed, t ∉ special := by
  by_contra! hex
  have h : fixed ⊆ special := fun t ht => hex t ht
  have hsize := Finset.card_le_card h
  omega

theorem ellipticDegree (m : ℕ) : 1 + m^2 + (m+1)^2 = 2*(m^2+m+1) := by ring

theorem unboundedDegree (B : ℕ) : ∃ m : ℕ, 2 ≤ m ∧ B < 1+m^2+(m+1)^2 := by
  refine ⟨B+2, by omega, ?_⟩
  rw [ellipticDegree]
  omega

/-- If a degree-e kernel polynomial splits, its jet order is too small.
The same bound controls the intersection of distinct return curves. -/
theorem jetReject {e D i j L : ℕ}
    (hi : i ≤ D*e^3) (hj : j ≤ D*e^3) (precision : 2*D*e^3 < L)
    (vanish : L ≤ i+j) : False := by
  rw [mul_assoc] at precision
  omega

/-- In the lattice basis (1,alpha), multiplication by alpha sends
(u,v) to (-d*v,u+c*v). The vector represents twice a fixed label. -/
theorem parityLabel (d : ℤ) :
    ∃ c u v : ℤ, (c = 0 ∨ c = 1) ∧ v = 1 ∧
      2 ∣ -d*v-u ∧ 2 ∣ (u+c*v)-v ∧ 0*c-(-d)*1 = d := by
  by_cases h : 2 ∣ d
  · exact ⟨1,0,1,Or.inr rfl,rfl,by omega,by decide,by ring⟩
  · exact ⟨0,1,1,Or.inl rfl,rfl,by omega,by decide,by ring⟩

theorem imaginaryRoot {d c : ℤ} (hd : 2 ≤ d) (hc : c = 0 ∨ c = 1) :
    c^2-4*d < 0 := by
  rcases hc with rfl | rfl <;> norm_num <;> omega

theorem swapTranslate {G : Type*} [AddCommGroup G] (t S : G)
    (torsion : S + S = 0) (nz : S ≠ 0) :
    t+S ≠ t ∧ t+S+S = t ∧ -(t+S)-(t+S)-S = -t-t-S := by
  refine ⟨fun h => nz (add_left_cancel (h.trans (add_zero t).symm)), ?_, ?_⟩
  · rw [add_assoc, torsion, add_zero]
  · rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      ← neg_add, add_add_add_comm, torsion, add_zero, neg_add]

theorem swapDegree {e : ℕ} (projection : 2*e = 1+1+2^2) : e = 3 := by omega

#print axioms parityLabel
#print axioms imaginaryRoot
#print axioms swapTranslate
#print axioms swapDegree
#print axioms primitiveOrder
#print axioms graphPrecision
#print axioms markedRH
#print axioms complement
#print axioms noHigherGenus
#print axioms normProduct
#print axioms chooseSign
#print axioms labelExists
#print axioms ellipticDegree
#print axioms unboundedDegree
#print axioms jetReject
end HigherDimDynamics.BoundaryDichotomy
