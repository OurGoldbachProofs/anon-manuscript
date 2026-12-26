import AlgebraicLifting.HStarV7.Obstruction
import AlgebraicLifting.HStarV7.Stapledon

/-! The unscaled split at the actual codegree is possible exactly in
the presence of a relative interior lattice point. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar Polynomial

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

theorem codegree_one_iff (hp : IntegralHull P) (hn : P.Nonempty) :
    dim P + 1 - (hStar P).natDegree = 1 ↔ 0 < count (intrinsicInterior ℝ P) 1 := by
  have hd := HStar.degree P
  have eq := HStar.coeff_top hp hn
  constructor
  · intro he
    have hg : (hStar P).natDegree = dim P := by omega
    have hu : hStar P ≠ 0 := by
      intro hz
      have ht := HStar.coeff_zero hp hn
      rw [hz,Polynomial.coeff_zero] at ht
      exact zero_ne_one ht
    have hx := leadingCoeff_ne_zero.mpr hu
    rw [leadingCoeff,hg,eq] at hx
    exact Nat.pos_of_ne_zero (fun h => hx (by rw [h,Nat.cast_zero]))
  intro hi
  have hh : (hStar P).coeff (dim P) ≠ 0 := by rw [eq]; positivity
  have hg := le_natDegree_of_ne_zero hh
  omega

theorem unscaled_iff (hp : IntegralHull P) (hn : P.Nonempty) :
    let s := (hStar P).natDegree
    let l := dim P + 1 - s
    (∃ A B : ℝ[X], hStar P = A + X^l * B ∧ Palindrome A (dim P) ∧
      Palindrome B (s-1) ∧ (∀ i, ∃ n : ℕ, A.coeff i = n) ∧ (∀ i, ∃ n : ℕ, B.coeff i = n)) ↔
      0 < count (intrinsicInterior ℝ P) 1 := by
  dsimp only
  have hd := HStar.degree P
  constructor
  · rintro ⟨A,B,he,ha,_,_,hb⟩
    refine unscaled_forces_interior hp hn (by omega) ha (fun i => ?_) he
    obtain ⟨n,h⟩ := hb i
    rw [h]
    exact Nat.cast_nonneg n
  intro hi
  obtain ⟨a,b,h⟩ := stapledon_decomposition hp hi
  have hl := (codegree_one_iff hp hn).mpr hi
  rw [hl,pow_one,show (hStar P).natDegree = dim P by omega]
  exact ⟨a,b,h.split,h.symmetricA,h.symmetricB,h.naturalA,h.naturalB⟩

end AlgebraicLifting.HStarV7
