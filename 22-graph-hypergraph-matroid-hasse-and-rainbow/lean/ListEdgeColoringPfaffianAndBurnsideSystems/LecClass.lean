import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassCross

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Layers

variable {p : ℕ} [Fact p.Prime] (hp : Odd p)

theorem encode_surjective (hp : Odd p) : Function.Surjective (encode (p := p)) := by
  intro c
  obtain ⟨d, t, h⟩ := exists_moving c
  obtain ⟨f, hf⟩ := exists_starter c false t hp (.inr d) (fun _ => Sum.inl_ne_inr) h
  obtain ⟨g, hg⟩ := exists_starter c true (-d + t) hp (.inl (-d)) (fun _ => Sum.inr_ne_inl)
    (cross_origin c h)
  obtain ⟨σ, hσ⟩ := exists_fixed c d t h f (hf 0)
  refine ⟨(σ, d, t, f, g), ?_⟩
  apply Subtype.ext
  apply Lec.Layers.ext
  intro i j
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      rw [row_encode, dataRow, left_l]
      exact (hf x y).symm
    | inr y =>
      rw [row_encode, dataRow, left_r]
      exact (hσ x y).symm
  | inr x =>
    cases j with
    | inl y =>
      rw [row_encode, dataRow, right_l, flip c.val]
      exact (hσ y x).symm
    | inr y =>
      rw [row_encode, dataRow, right_r]
      exact (hg x y).symm

/-- Every board invariant under the diagonal translation action is uniquely
encoded by two starters, two offsets and a permutation fixing zero. -/
noncomputable def classification (hp : Odd p) : SymmetricBoard p ≃ Data p :=
  (Equiv.ofBijective encode ⟨encode_injective, encode_surjective hp⟩).symm

theorem classification_symm (hp : Odd p) (D : Data p) :
    (classification hp).symm D = encode D := rfl

theorem classification_encode (hp : Odd p) (D : Data p) :
    classification hp (encode D) = D := (classification hp).apply_symm_apply D

theorem decode_row (hp : Odd p) (c : SymmetricBoard p) (i : V p) :
    row c.val i = dataRow (classification hp c) i := by
  have h := (classification hp).symm_apply_apply c
  rw [classification_symm] at h
  exact (congrArg (fun q : SymmetricBoard p => row q.val i) h).symm

end Lec.Layers
