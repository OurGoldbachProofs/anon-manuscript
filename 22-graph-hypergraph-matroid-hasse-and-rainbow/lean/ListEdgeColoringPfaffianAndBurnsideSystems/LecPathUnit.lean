import ListEdgeColoringPfaffianAndBurnsideSystems.LecPathWilson

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Cyclic


variable {p : ℕ} [Fact p.Prime]

theorem path_det_sign (ho : Odd p) :
    ∃ u : ℤˣ, Path.term (order ho) Path.evens =
      ((u : ℤ) : ZMod p) * (Matrix.vandermonde (labels p)).det := by
  let x := Path.evens (I := Half p) (p := p)
  let v := Delta.col 1 x ∘ (order ho).symm
  have hv : Function.Bijective v :=
    (Fintype.bijective_iff_injective_and_card v).mpr
      ⟨Function.Injective.comp (Path.evens_valid (order ho)) (order ho).symm.injective,
        by rw [Fintype.card_fin,ZMod.card]⟩
  let τ := (Equiv.ofBijective _ hv).trans (labels p).symm
  refine ⟨Equiv.Perm.sign τ,?_⟩
  change (Matrix.vandermonde v).det = _
  have h : Matrix.vandermonde v = (Matrix.vandermonde (labels p)).submatrix τ id := by
    ext i j
    simp [Matrix.vandermonde_apply,τ]
  rw [h, Matrix.det_permute]

theorem starter_explicit (ho : Odd p) :
    ∃ u : ℤˣ, (total p : ZMod p) =
      (((p-1)/2).factorial : ZMod p) ^ 2 * (u : ℤ) := by
  obtain ⟨u,hu⟩ := path_det_sign ho
  refine ⟨u,?_⟩
  have hn := Matrix.det_vandermonde_ne_zero_iff.mpr (labels p).injective
  apply mul_right_cancel₀ hn
  rw [alternant_sum ho, half_product]
  change _ * (∑ x : Half p → ZMod p, Path.term (order ho) x) = _
  rw [Path.exact_sum (order ho) (Path.evens_valid (order ho)), half_card ho, hu]
  ring

theorem starter_square (ho : Odd p) : (total p : ZMod p) ^ 2 = 1 := by
  obtain ⟨u,hu⟩ := starter_explicit ho
  rw [hu, mul_pow, half_square ho]
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

end Lec.Cyclic

