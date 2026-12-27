import ListEdgeColoringPfaffianAndBurnsideSystems.LecDecode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Cyclic
variable {p : ℕ} [Fact p.Prime]

noncomputable def labels (p : ℕ) [Fact p.Prime] : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv

noncomputable def order (hp : Odd p) : Option (Half p × Bool) ≃ Fin p :=
  (index hp).trans (labels p).symm

noncomputable def value (hp : Odd p) (x : Half p → ZMod p) :=
  (Matrix.vandermonde (Delta.col Subtype.val x ∘ (order hp).symm)).det

theorem value_decode (hp : Odd p) (x : Half p → ZMod p) :
    value hp x = (Matrix.vandermonde (decode hp x ∘ labels p)).det := rfl

theorem value_vanish (hp : Odd p) (x : Half p → ZMod p) (hx : x ∉ Set.range positions) :
    value hp x = 0 := by
  by_contra hn
  rw [value_decode] at hn
  have hi := Matrix.det_vandermonde_ne_zero_iff.mp hn
  apply hx
  apply realize hp
  intro a b
  obtain ⟨a, rfl⟩ := (labels p).surjective a
  obtain ⟨b, rfl⟩ := (labels p).surjective b
  exact fun h => congrArg _ (hi h)

theorem value_valid (hp : Odd p) (f : Layers.Starter p) :
    value hp (positions f) =
      (Layers.sgn f : ZMod p) * (Matrix.vandermonde (labels p)).det := by
  rw [value_decode, decode_positions]
  let e := (labels p).symm.permCongr f.val
  have hm : Matrix.vandermonde (f.val ∘ labels p) =
      (Matrix.vandermonde (labels p)).submatrix e id := by
    ext i j
    simp [Matrix.vandermonde_apply, e, Equiv.permCongr_apply]
  rw [hm, Matrix.det_permute, Equiv.Perm.sign_permCongr]
  rfl

theorem alternant_sum (hp : Odd p) :
    (total p : ZMod p) * (Matrix.vandermonde (labels p)).det =
      (∏ i : Half p, i.val) *
      ∑ x : Half p → ZMod p, (Matrix.vandermonde (Delta.col 1 x ∘ (order hp).symm)).det := by
  rw [← Delta.sum_vandermonde (order hp) (fun i : Half p => i.val), total,
    Int.cast_sum, Finset.sum_mul]
  exact Fintype.sum_of_injective positions (positions_inj hp) _ (value hp)
    (value_vanish hp) (fun f => (value_valid hp f).symm)

end Cyclic

end Lec
