import Slots
import Mathlib.Algebra.Field.ZMod

open Polynomial
noncomputable section
namespace Slot

variable {R : Type*} [CommRing R] [CharP R 3]

def twist (q : R[X]) := q.map (frobenius R 3)

theorem mapTwist {S : Type*} [CommRing S] [CharP S 3] (φ : R →+* S) (q : R[X]) :
    twist (q.map φ) = (twist q).map φ := by
  simp only [twist, Polynomial.map_map]
  congr 1
  ext x
  simp [frobenius_def]

theorem splitCollapse {L : Type*} [Field L] [CharP L 3] (q w : L[X]) (hq : q.Splits) :
    resultant q (lift3 w) q.natDegree (w.natDegree * 3) =
    resultant (twist q) w q.natDegree w.natDegree := by
  have hd : (lift3 w).natDegree = w.natDegree * 3 := by simp [lift3, natDegree_comp]
  have ht : (twist q).natDegree = q.natDegree :=
    natDegree_map_eq_of_injective (frobenius_inj L 3) q
  rw [resultant_eq_prod_eval _ _ _ hd.le hq]
  conv => rhs; arg 3; rw [← ht]
  unfold twist
  rw [resultant_eq_prod_eval _ _ _ le_rfl (hq.map (frobenius L 3))]
  simp only [leadingCoeff_map_of_injective (frobenius_inj L 3), hq.roots_map,
    Multiset.map_map, frobenius_def, lift3, eval_comp, eval_pow, eval_X, Function.comp_def]
  rw [mul_comm w.natDegree, pow_mul]

theorem descend {S : Type*} [CommRing S] [CharP S 3] (φ : R →+* S)
    (hi : Function.Injective φ) (q w : R[X])
    (h : resultant (q.map φ) (lift3 (w.map φ)) (q.map φ).natDegree ((w.map φ).natDegree * 3) =
      resultant (twist (q.map φ)) (w.map φ) (q.map φ).natDegree (w.map φ).natDegree) :
    resultant q (lift3 w) q.natDegree (w.natDegree * 3) =
    resultant (twist q) w q.natDegree w.natDegree := by
  apply hi
  have e : lift3 (w.map φ) = (lift3 w).map φ := by simp [lift3, Polynomial.map_comp]
  rw [mapTwist, e, natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
    resultant_map_map, resultant_map_map] at h
  exact h

theorem domainCollapse [IsDomain R] (q w : R[X]) :
    resultant q (lift3 w) q.natDegree (w.natDegree * 3) =
    resultant (twist q) w q.natDegree w.natDegree := by
  let φ := algebraMap R (FractionRing R)
  have hi := FaithfulSMul.algebraMap_injective R (FractionRing R)
  let := charP_of_injective_ringHom hi 3
  apply descend φ hi
  let ψ := algebraMap (FractionRing R) (q.map φ).SplittingField
  let := charP_of_injective_ringHom ψ.injective 3
  exact descend ψ ψ.injective _ _ (splitCollapse _ _ (SplittingField.splits _))

theorem collapse (q w : R[X]) :
    resultant (lift3 w) q = resultant w (twist q) w.natDegree q.natDegree := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let := charP_of_injective_ringHom (MvPolynomial.C_injective R (ZMod 3)) 3
  let φ := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 3) R) (id : R → R)
  have hs : Function.Surjective φ := fun x => ⟨MvPolynomial.X x, by simp [φ]⟩
  obtain ⟨q', hq, eq⟩ := exists_degree_eq_of_mem_lifts (Polynomial.map_surjective φ hs q)
  obtain ⟨w', hw, ew⟩ := exists_degree_eq_of_mem_lifts (Polynomial.map_surjective φ hs w)
  have e : lift3 (w'.map φ) = (lift3 w').map φ := by simp [lift3, Polynomial.map_comp]
  have hd : (lift3 w).natDegree = w.natDegree * 3 := by
    rw [lift3, ← expand_eq_comp_X_pow, natDegree_expand]
  rw [hd, resultant_comm, resultant_comm w, ← hw, ← hq, e, mapTwist,
    resultant_map_map, resultant_map_map, hw, hq, ← natDegree_eq_natDegree eq,
    ← natDegree_eq_natDegree ew, domainCollapse]
  rw [mul_right_comm, pow_mul, show ((-1 : R) ^ (w'.natDegree * q'.natDegree)) ^ 3 =
    (-1 : R) ^ (w'.natDegree * q'.natDegree) by rw [← pow_mul, mul_comm, pow_mul]; norm_num]

theorem twistD (b c : R[X]) : twist (D b c) = P b c := by
  simp only [twist, D, lift3, P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    ← expand_eq_comp_X_pow, map_frobenius_expand]

theorem resultantCollapse (w b c : R[X]) :
    resultant (lift3 w) (D b c) = resultant w (P b c) w.natDegree (D b c).natDegree := by
  rw [collapse, twistD]

theorem exactCollapse [IsReduced R] (w b c : R[X]) :
    resultant (lift3 w) (D b c) = resultant w (P b c) := by
  rw [resultantCollapse, ← twistD, twist, natDegree_map_eq_of_injective (frobenius_inj R 3)]

end Slot
