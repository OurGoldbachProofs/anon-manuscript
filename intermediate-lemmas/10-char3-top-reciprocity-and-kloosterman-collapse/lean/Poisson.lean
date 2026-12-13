import Residue

open Polynomial Finset
noncomputable section
namespace Top3
local notation "R" => Polynomial (ZMod 3)

abbrev Box (n : ℕ) := ↥(degreeLT (ZMod 3) n)

scoped instance boxFinite (n : ℕ) : Fintype (Box n) :=
  Fintype.ofEquiv _ (degreeLTEquiv (ZMod 3) n).toEquiv.symm

theorem boxCard (n : ℕ) : Fintype.card (Box n) = 3 ^ n := by
  rw [Fintype.card_congr (degreeLTEquiv (ZMod 3) n).toEquiv]
  simp

variable {D x : R} {M n : ℕ}

theorem psiZero (D : R) : psi D 0 = 1 := by simp [psi, res]

def dualChar (D x : R) (n : ℕ) : AddChar (Box n) ℂ where
  toFun h := psi D (h.val * x)
  map_zero_eq_one' := by simp [psiZero]
  map_add_eq_mul' a b := by simp only [Submodule.coe_add, add_mul, psiAdd]

/-- The leading term of x supplies a separating monomial. -/
theorem separates (hd : D ≠ 0) (hx : x.degree < ↑D.natDegree)
    (hl : ¬x.degree < ↑M) : dualChar D x (D.natDegree - M) ≠ 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hl
  have hu := (natDegree_lt_iff_degree_lt hx0).mpr hx
  rw [← natDegree_lt_iff_degree_lt hx0] at hl
  let k := D.natDegree - 1 - x.natDegree
  have hk : k < D.natDegree - M := by unfold k; omega
  let t : Box (D.natDegree - M) :=
    ⟨X ^ k, mem_degreeLT.mpr (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hk)⟩
  have he : (X ^ k * x).natDegree = D.natDegree - 1 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hx0, natDegree_X_pow]
    unfold k
    omega
  intro h
  have ha := DFunLike.congr_fun h t
  change ZMod.stdAddChar (res D (X ^ k * x)) = (1 : ℂ) at ha
  rw [← (ZMod.stdAddChar (N := 3)).map_zero_eq_one] at ha
  have hz := ZMod.injective_stdAddChar ha
  rw [res, (mod_eq_self_iff hd).mpr (degree_lt_degree (by omega)), ← he,
    coeff_natDegree] at hz
  exact div_ne_zero (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) hx0))
    (leadingCoeff_ne_zero.mpr hd) hz

theorem boxOrthogonality (hd : D ≠ 0) (hx : x.degree < ↑D.natDegree) (M : ℕ) :
    (∑ h : Box (D.natDegree - M), psi D (h.val * x)) =
      if x.degree < ↑M then (3 : ℂ) ^ (D.natDegree - M) else 0 := by
  split
  next hl =>
    have ht (h : Box (D.natDegree - M)) : psi D (h.val * x) = 1 := by
      by_cases hx0 : x = 0
      · simp [hx0, psiZero]
      by_cases hh0 : h.val = 0
      · simp [hh0, psiZero]
      have hh := (natDegree_lt_iff_degree_lt hh0).mpr (mem_degreeLT.mp h.property)
      have hm := (natDegree_lt_iff_degree_lt hx0).mpr hl
      have hs : (h.val * x).degree < ↑(D.natDegree - 1) := by
        rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hh0 hx0), natDegree_mul hh0 hx0]
        omega
      rw [psi, resShort hd hs, AddChar.map_zero_eq_one]
    simp [ht, boxCard]
  next hl => exact AddChar.sum_eq_zero_of_ne_one (separates hd hx hl)

/-- Unnormalized finite Poisson formula for arbitrary complex weights. -/
theorem poisson (hd : D ≠ 0) (hm : M ≤ D.natDegree) (w : R → ℂ) :
    (3 : ℂ) ^ (D.natDegree - M) * ∑ x : Box M, w x.val =
      ∑ h : Box (D.natDegree - M), ∑ x : Box D.natDegree, w x.val * psi D (h.val * x.val) := by
  rw [sum_comm, mul_sum]
  simp_rw [← Finset.mul_sum, fun x : Box D.natDegree =>
    boxOrthogonality hd (mem_degreeLT.mp x.property) M, mul_ite, mul_zero]
  rw [← sum_filter, mul_sum]
  refine sum_bij (fun x _ => (⟨x.val, degreeLT_mono hm x.property⟩ : Box D.natDegree)) ?_ ?_ ?_ ?_
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _, mem_degreeLT.mp x.property⟩
  · exact fun _ _ _ _ h => Subtype.ext (congrArg (fun a : Box D.natDegree => a.val) h)
  · intro x hx
    exact ⟨⟨x.val, mem_degreeLT.mpr (mem_filter.mp hx).2⟩, mem_univ _, rfl⟩
  · exact fun _ _ => mul_comm _ _

end Top3
