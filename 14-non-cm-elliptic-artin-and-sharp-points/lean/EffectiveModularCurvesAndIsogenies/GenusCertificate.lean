module
public import EffectiveModularCurvesAndIsogenies.CuspGrowth
public import EffectiveModularCurvesAndIsogenies.BranchCongruences
public import EffectiveModularCurvesAndIsogenies.CuspDivisorSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
def genus (n : ℕ) := (12 + psi n - correction n) / 12

def genusZero : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,13,16,18,25]
def genusOne : List ℕ := [11,14,15,17,19,20,21,24,27,32,36,49]
def genusTwo : List ℕ := [22,23,26,28,29,31,37,50]

def Rows (n m u v c : ℕ) : Prop := psi n = m ∧ nuTwo n = u ∧ nuThree n = v ∧ cusp n = c

theorem row_one : Rows 1 1 1 1 1 := by
  simp [Rows, psi, nuTwo, nuThree, cusp, assemble_one]

theorem row_power (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    Rows (p^e) (indexFactor p e) (ellipticFactor 2 rootsTwo p e)
      (ellipticFactor 3 rootsThree p e) (cuspFactor p e) := by
  simp [Rows, psi, nuTwo, nuThree, cusp, assemble_power _ hp he]

theorem row_product {a m u v c b k w x z : ℕ} (ra : Rows a m u v c) (rb : Rows b k w x z)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    Rows (a*b) (m*k) (u*w) (v*x) (c*z) := by
  obtain ⟨r,s,t,l⟩ := ra
  obtain ⟨r',s',t',l'⟩ := rb
  rw [← r, ← s, ← t, ← l, ← r', ← s', ← t', ← l']
  simp [Rows, psi, nuTwo, nuThree, cusp, assemble_mul _ ha hb h]

def SmallCensus (n g : ℕ) : Prop :=
  (g = 0 ↔ n ∈ genusZero) ∧ (g = 1 ↔ n ∈ genusOne) ∧ (g = 2 ↔ n ∈ genusTwo)

def Checked (n : ℕ) := correction n ≤ 12 + psi n ∧ SmallCensus n (genus n)
def Through (b : ℕ) := ∀ n, 0 < n → n ≤ b → Checked n

theorem start_range : Through 0 := fun _ h k => False.elim ((Nat.not_le.mpr h) k)

theorem extend_range {n m u v c : ℕ} (h : Through n) (r : Rows (n+1) m u v c)
    (ok : 3*u + 4*v + 6*c ≤ 12+m ∧
      SmallCensus (n+1) ((12+m - (3*u + 4*v + 6*c))/12)) : Through (n+1) := by
  intro i hi hi'
  rcases Nat.eq_or_lt_of_le hi' with rfl | hlt
  · obtain ⟨s,t,x,y⟩ := r
    unfold Checked genus correction
    rw [s,t,x,y]
    exact ok
  · exact h i hi (by omega)

#print axioms row_one
#print axioms row_power
#print axioms row_product
#print axioms start_range
#print axioms extend_range
end EffectiveModularCurvesAndIsogenies
