import Mathlib

open Polynomial
noncomputable section
namespace Top3

variable {D E f g : Polynomial (ZMod 3)}

def res (D f : Polynomial (ZMod 3)) : ZMod 3 :=
  (f % D).coeff (D.natDegree - 1) / D.leadingCoeff

def psi (D f : Polynomial (ZMod 3)) : ℂ := ZMod.stdAddChar (res D f)

theorem resAdd (D f g : Polynomial (ZMod 3)) :
    res D (f + g) = res D f + res D g := by
  simp only [res, Polynomial.add_mod, coeff_add, add_div]

theorem psiAdd (D f g : Polynomial (ZMod 3)) :
    psi D (f + g) = psi D f * psi D g := by
  rw [psi, resAdd, AddChar.map_add_eq_mul]
  rfl

theorem resCongr (h : D ∣ f - g) : res D f = res D g := by
  have e := EuclideanDomain.mod_eq_zero.mpr h
  rw [Polynomial.sub_mod, sub_eq_zero] at e
  simp only [res, e]

theorem resScale (he : E ≠ 0) (hd : D ≠ 0) (f : Polynomial (ZMod 3)) :
    res (E * D) (E * f) = res D f := by
  by_cases h : D.natDegree = 0
  · have hz : f % D = 0 := by
      have ht := degree_mod_lt f hd
      rw [degree_eq_natDegree hd, h] at ht
      by_contra hn
      rw [degree_eq_natDegree hn] at ht
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp ht)
    simp [res, Polynomial.mul_mod_mul_left, hz]
  have hl : (f % D).natDegree ≤ D.natDegree - 1 :=
    Nat.le_sub_one_of_lt (natDegree_mod_lt f h)
  rw [res, Polynomial.mul_mod_mul_left, natDegree_mul he hd, leadingCoeff_mul,
    Nat.add_sub_assoc (by omega : 1 ≤ D.natDegree),
    coeff_mul_add_eq_of_natDegree_le le_rfl hl]
  unfold res
  field_simp [leadingCoeff_ne_zero.mpr he]
  rw [coeff_natDegree, mul_comm]

theorem resShort (hd : D ≠ 0) (hf : f.degree < ↑(D.natDegree - 1)) :
    res D f = 0 := by
  have ht : f.degree < D.degree := by
    rw [degree_eq_natDegree hd]
    exact hf.trans_le (WithBot.coe_le_coe.mpr (Nat.sub_le _ _))
  rw [res, (mod_eq_self_iff hd).mpr ht,
    (degree_lt_iff_coeff_zero _ _).mp hf _ le_rfl, zero_div]

theorem partialFraction {f' : Polynomial (ZMod 3)} (hd : D ≠ 0) (he : E ≠ 0)
    (h : D * E ∣ E * f - D * g - (f' : Polynomial (ZMod 3)))
    (hs : f'.degree < ↑((D * E).natDegree - 1)) : psi D f = psi E g := by
  have hz := (resCongr h).trans (resShort (mul_ne_zero hd he) hs)
  have ht := resScale he hd f
  rw [mul_comm E D] at ht
  have eq := resAdd (D * E) (E * f - D * g) (D * g)
  rw [sub_add_cancel, hz, zero_add, ht, resScale hd he] at eq
  simp only [psi, eq]

end Top3
