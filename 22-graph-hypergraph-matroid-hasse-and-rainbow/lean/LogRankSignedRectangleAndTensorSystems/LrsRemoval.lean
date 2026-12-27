import LogRankSignedRectangleAndTensorSystems.LrsResidual
import LogRankSignedRectangleAndTensorSystems.LrsStripRank
import LogRankSignedRectangleAndTensorSystems.LrsSQuasi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {A a : Finset X} {B b : Finset Y} {c P : ℕ}

theorem remove_rows (ha : a ⊆ A) (h : A.card * B.card ≤ P * (a.card * B.card))
    (solve : Can M a B c) : Shrinks M A B (P+1) P c := by
  classical
  refine ⟨A \ a, Finset.sdiff_subset, B, Finset.Subset.refl _, ?_, ?_⟩
  · have eq : (A \ a).card + a.card = A.card := by
      rw [Finset.card_sdiff_of_subset ha, Nat.sub_add_cancel (Finset.card_le_card ha)]
    have e := congrArg (fun n => n * B.card) eq
    rw [Nat.add_mul] at e
    nlinarith only [e, congrArg (fun n => P * n) e, h]
  · intro R hR S hS hd
    rcases hd with hr|hs
    · apply solve.mono _ hS le_rfl
      intro x hx
      by_contra bad
      exact Finset.disjoint_left.mp hr hx (Finset.mem_sdiff.mpr ⟨hR hx,bad⟩)
    · exact Can.empty (.inr (Finset.eq_empty_iff_forall_notMem.mpr
        (fun _ hy => Finset.disjoint_left.mp hs hy (hS hy))))

theorem remove_cols (hb : b ⊆ B) (h : A.card * B.card ≤ P * (A.card * b.card))
    (solve : Can M A b c) : Shrinks M A B (P+1) P c := by
  classical
  refine ⟨A, Finset.Subset.refl _, B \ b, Finset.sdiff_subset, ?_, ?_⟩
  · have eq : (B \ b).card + b.card = B.card := by
      rw [Finset.card_sdiff_of_subset hb, Nat.sub_add_cancel (Finset.card_le_card hb)]
    have e := congrArg (fun n => A.card * n) eq
    rw [Nat.mul_add] at e
    nlinarith only [e, congrArg (fun n => P * n) e, h]
  · intro R hR S hS hd
    rcases hd with hr|hs
    · exact Can.empty (.inl (Finset.eq_empty_iff_forall_notMem.mpr
        (fun _ hx => Finset.disjoint_left.mp hr hx (hR hx))))
    · apply solve.mono hR _ le_rfl
      intro y hy
      by_contra bad
      exact Finset.disjoint_left.mp hs hy (Finset.mem_sdiff.mpr ⟨hS hy,bad⟩)

theorem lift_large {t : ℕ} (h : Large (block M A B) t) :
    ∃ a ⊆ A, ∃ b ⊆ B, A.card*B.card ≤ 2^t*(a.card*b.card) ∧
      ∃ v : ℝ, ∀ i ∈ a, ∀ j ∈ b, M i j = v := by
  classical
  obtain ⟨u,v,hu,z,hz⟩ := h
  refine ⟨u.image Subtype.val, ?_, v.image Subtype.val, ?_, ?_, z, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact i.property
  · intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact j.property
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
    simpa only [Fintype.card_coe] using hu
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact hz _ hx _ hy

theorem one_removal {r t : ℕ} (hr : (block M A B).rank ≤ r)
    (h : Large (block M A B) t)
    (solve : ∀ u ⊆ A, ∀ v ⊆ B, (block M u v).rank ≤ (r+1)/2 → Can M u v c) :
    Shrinks M A B (2^t+1) (2^t) c := by
  obtain ⟨u,hu,v,hv,vol,z,hz⟩ := lift_large h
  rcases small_strip M hu hv hz hr with ha|hb
  · exact remove_rows hu (vol.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Finset.card_le_card hv))))
      (solve _ hu _ (Finset.Subset.refl _) ha)
  · exact remove_cols hv (vol.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Finset.card_le_card hu))))
      (solve _ (Finset.Subset.refl _) _ hv hb)

end LogRankSignedRectangleAndTensorSystems
