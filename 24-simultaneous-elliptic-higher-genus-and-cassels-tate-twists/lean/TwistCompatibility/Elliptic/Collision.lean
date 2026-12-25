import TwistCompatibility.Elliptic.Roots

noncomputable section
namespace TwistCompatibility.Elliptic.Normalized
open Boundary (Pair F)
open Restoration
open TwistCompatibility.Upstream.Graph (A)

theorem shear_value (v : Pair) : shear v = ![v 0,v 0 + v 1] := rfl
theorem swap_value (v : Pair) : swap v = ![v 1,v 0] := rfl

namespace Curve
variable (E : Curve)

theorem common_depth {q : ℕ} (hq : q.Prime) (hH : q ∣ E.H) (hK : q ∣ E.K) :
    min (E.depth q) (E.other q) = 1 := by
  have hd := (Nat.squarefree_iff_factorization_le_one E.primitive.ne_zero).mp E.primitive q
  rw [Nat.factorization_gcd E.Hpos E.Kpos, Finsupp.inf_apply] at hd
  have ha := hq.factorization_pos_of_dvd E.Hpos hH
  have hb := hq.factorization_pos_of_dvd E.Kpos hK
  unfold depth other
  exact le_antisymm hd (le_min ha hb)

/-- After reordering the nearest pair, use their first entry and their sum.
In the last case (H,K) this is precisely a swap of the original entries. -/
theorem node_basis {q : ℕ} (hq : q.Prime) (h : ¬(q ∣ E.H ∧ q ∣ E.K)) (v : Pair) :
    basis (E.order q) v = shear (basis (E.positions q).1 v) := by
  rw [order,ite_eq_right h,positions]
  by_cases hh : q ∣ E.H
  · have hk : ¬q ∣ E.K := fun e => h ⟨hh,e⟩
    have ht : E.depth q > E.other q := by
      rw [other,Nat.factorization_eq_zero_of_not_dvd hk]
      exact hq.factorization_pos_of_dvd E.Hpos hh
    rw [ite_eq_right hk,ite_eq_left hh,ite_eq_left ht]
    rfl
  by_cases hk : q ∣ E.K
  · have ht : E.other q > E.depth q := by
      rw [depth,Nat.factorization_eq_zero_of_not_dvd hh]
      exact hq.factorization_pos_of_dvd E.Kpos hk
    rw [ite_eq_left hk,ite_eq_right (not_lt.mpr ht.le),ite_eq_left ht]
    change v = shear (shear v)
    simp only [shear_value]
    ext i
    fin_cases i <;> simp; grind
  rw [ite_eq_right hk,ite_eq_right hh]
  have ht : E.depth q = E.other q := by
    rw [depth,other,Nat.factorization_eq_zero_of_not_dvd hk,Nat.factorization_eq_zero_of_not_dvd hh]
  rw [ht,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _)]
  change swap v = shear (shear (swap v))
  simp only [shear_value]
  ext i
  fin_cases i <;> simp; grind

end Curve

/-- The two coordinates here refer to the closest pair, before the shear. -/
def nodeRule (e γ z : F) (even : Bool) (v u : Pair) :=
  if even ∧ γ+e+z ≠ 0 then v = 0
  else v 0 = v 1 ∧ u 0 + u 1 = (if even then 0 else γ+e+z) * v 0

theorem node_test (e γ z : F) (even : Bool) (v u : Pair) :
    (Kind.rule e (.node γ even) (z + Kind.flip e (.node γ even))).test (shear v,shear u) = 0 ↔
      nodeRule e γ z even v u := by
  have hc (t : F) : (collision e t).test (shear v,shear u) = 0 ↔
      v 0 = v 1 ∧ u 0 + u 1 = t*v 0 := by
    change ![v 0 + v 1,u 0 + u 1 + t*v 0] = (0 : Pair) ↔ _
    rw [funext_iff,Fin.forall_fin_two]
    simp [CharTwo.add_eq_zero]
  have hu : (units e).test (shear v,shear u) = 0 ↔ v = 0 := shear.map_eq_zero_iff
  cases even
  · simpa [Kind.rule,Kind.flip,multiplicative,nodeRule] using hc (γ+e+z)
  have he : z + (1+γ+e) = 0 ↔ γ+e+z ≠ 0 := by clear hc hu; revert e γ z; decide +kernel
  simp only [Kind.rule,Kind.flip,multiplicative,nodeRule,↓reduceIte,
    Bool.true_and,beq_iff_eq,true_and,he]
  split
  · exact hu
  · rename_i h
    have hz : 1 + (z + (1+γ+e)) = 0 := by grind
    rw [hz]
    exact hc 0

theorem odd_star_matrix (e β γ z : F) :
    A (β+γ) e (z+β) = !![β+γ,β+z; β+z+e,β+γ+e] := by
  have h : (z+β)^2 = z+β := by revert z β; decide +kernel
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A,Upstream.Graph.J,h] <;> grind

theorem even_star_matrix (e β γ δ z : F) :
    starMatrix e β γ δ + z • LinearMap.id = starMatrix e (β+z) (γ+z) (δ+z) := by
  apply LinearMap.ext
  intro v
  ext j
  fin_cases j <;> simp [starMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> grind

end TwistCompatibility.Elliptic.Normalized
