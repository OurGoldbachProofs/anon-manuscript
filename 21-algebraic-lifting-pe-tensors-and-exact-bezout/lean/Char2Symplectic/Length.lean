import Char2Symplectic.VisitWords
import Char2Symplectic.CyclicOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Module Polynomial
variable {I K : Type*} [Field K]

/-- The univariate complementary orders come from the two-cofactor
identity. No squarefree assumption on either polynomial is used. -/
theorem splitLoss (a b p g : K[X]) (u : K) (x y n w : ℕ)
    (hu : u ≠ 0) (hp : p ≠ 0) (hg : g ≠ 0)
    (da : a.natDegree + x = n) (db : b.natDegree + y = n)
    (dp : p.natDegree = n) (dg : g.natDegree = w)
    (eq : a*b = C u*p*g) : x+y+w = n := by
  have ne := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hu) hp) hg
  rw [← eq] at ne
  have d := congrArg natDegree eq
  rw [natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hu) hp) hg,
    natDegree_mul (C_ne_zero.mpr hu) hp,natDegree_C,dp,dg] at d
  omega

/-- In dimension four the reverse path would have to realize every
interior visit with the leading coefficient of its resolvent. -/
theorem quarticAnyLength (s : Finset I) (a b : I → ℕ)
    (cover : ∀ i ∈ s, a i + b i + 2 = 4)
    (positive : ∀ i ∈ s, 1 ≤ a i ∧ 1 ≤ b i)
    (lead bare : K) (nz : lead ≠ 0)
    (path : (∀ i ∈ s, b i = 1) → lead = bare) (orth : bare = 0) : False := by
  have all : ∀ i ∈ s, b i = 1 := by
    intro i hi
    have := cover i hi
    have := positive i hi
    omega
  exact nz ((path all).trans orth)

/-- If the effective numerator at the other endpoint has order
x+1-w and vanishes on deletion, the dropped degree is at most x. -/
theorem vectorLoss (x w l : ℕ) (h : x+1 = w+l) (vanish : 0 < l) : w ≤ x := by
  omega

/-- The two adjacent factors at a site without self-response, when both
neighbours have zero self-response. -/
theorem octicSite [CharP K 2] (m X Y : K[X]) (w z : ℕ)
    (nx : X ≠ 0) (ny : Y ≠ 0) (mx : m ∣ X) (my : m ∣ Y)
    (dx : m ∣ derivative X) (dy : m ∣ derivative Y)
    (size : w = 2 ∨ w = 4) (vx : w ≤ X.natDegree) (vy : w ≤ Y.natDegree)
    (roots : w = 2 → 3 ≤ X.natDegree ∧ 3 ≤ Y.natDegree)
    (h : X.natDegree + Y.natDegree + z = 8) (positive : 1 ≤ z) :
    w = 2 ∧ 3 ≤ X.natDegree ∧ 3 ≤ Y.natDegree ∧ m.natDegree ≤ 2 := by
  have e : w = 2 := by omega
  obtain ⟨a,b⟩ := roots e
  refine ⟨e,a,b,?_⟩
  rcases le_or_gt X.natDegree 3 with small|large
  · exact smallOrbit m X nx small mx dx
  exact smallOrbit m Y ny (by omega) my dy

/-- A path on a single traversal has endpoint denominator bounded by
the orbit degree. -/
theorem noSinglePass (w x orbit : ℕ) (hw : w = 2 ∨ w = 4)
    (vx : w ≤ x) (root : w = 2 → 3 ≤ x)
    (small : orbit ≤ 2) (openPath : Prop) (cap : openPath → x ≤ orbit) :
    ¬openPath := by
  intro hc
  specialize cap hc
  omega

theorem countLoss (s : Finset I) (z : I → ℕ) (lo : ∀ j ∈ s, 1 ≤ z j) :
    s.card ≤ ∑ j ∈ s, z j := by
  simpa using (Finset.sum_le_sum lo)

theorem lastLength (s : Finset I) (z : I → ℕ) (x y : ℕ)
    (many : 2 ≤ s.card) (lo : ∀ j ∈ s, 1 ≤ z j)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (eq : x+y+(∑ j ∈ s, z j) = 8) :
    s.card = 2 ∧ x = 3 ∧ y = 3 ∧ ∀ j ∈ s, z j = 1 := by
  have h := countLoss s z lo
  refine ⟨by omega,by omega,by omega,?_⟩
  intro j hj
  have small : z j ≤ 1 := by
    by_contra! large
    have lt := Finset.sum_lt_sum lo ⟨j,hj,large⟩
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at lt
    omega
  exact le_antisymm small (lo j hj)

theorem exceptionalLength (s : Finset I) (z : I → ℕ) (x y : ℕ)
    (many : 2 ≤ s.card) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (eq : x+y+(∑ j ∈ s, z j) = 4)
    (crosses : I → Prop) (lo : ∀ j ∈ s, 1 ≤ z j)
    (lap : ∀ j ∈ s, crosses j → 2 ≤ z j)
    (linear : (∀ j ∈ s, ¬crosses j) → 2 ≤ x) : False := by
  have h := countLoss s z lo
  have e : ∀ j ∈ s, ¬crosses j := by
    intro j hj hc
    have lt := Finset.sum_lt_sum lo ⟨j,hj,lap j hj hc⟩
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at lt
    omega
  specialize linear e
  omega

theorem fourEnd {V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset I) (z : I → ℕ) (x y : ℕ)
    (many : 2 ≤ s.card) (lo : ∀ j ∈ s, 1 ≤ z j)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (eq : x+y+(∑ j ∈ s, z j) = 8)
    {f : V →ₗ[K] K} {A B : End K V} {v : V} {a b : K}
    (ha : x = 3 → A v = a • v) (hb : y = 3 → ∀ u, f (B u) = b * f u)
    (base : f v = 0) (ab : f (A (B v)) = 0)
    (lead : s.card = 2 → x = 3 → y = 3 → (∀ j ∈ s, z j = 1) → visitSum f A B 1 v ≠ 0) :
    False := by
  obtain ⟨k,i,j,g⟩ := lastLength s z x y many lo hx hy eq
  exact lead k i j g (sixVisits (ha i) (hb j) base ab)

end Char2Symplectic.Network
