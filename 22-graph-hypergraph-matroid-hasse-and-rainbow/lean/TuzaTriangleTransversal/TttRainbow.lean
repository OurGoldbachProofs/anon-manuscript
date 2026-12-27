import TuzaTriangleTransversal.TttFill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {X I E : Type} [DecidableEq X] [DecidableEq I]
variable {P : X → Prop} {r : X → Finset E} {f : X → I} {U : Finset I}

def Palette (P : X → Prop) (f : X → I) (U : Finset I) (x : X) : Prop := P x ∧ f x ∈ U

omit [DecidableEq X] in
theorem boundary_nonzero (hU : U.Nonempty) : boundary (atom U) ≠ 0 := by
  obtain ⟨i,hi⟩ := hU
  intro h
  have he := congrArg (fun c : BinaryChain I => c (U.erase i)) h
  rw [boundary_atom] at he
  change ((∑ x ∈ U, atom (U.erase x)) : BinaryChain I) (U.erase i) = _ at he
  let F := Finsupp.lapply (R := ZMod 2) (M := ZMod 2) (U.erase i)
  change F (∑ x ∈ U, atom (U.erase x)) = F 0 at he
  rw [map_zero,map_sum,Finset.sum_eq_single_of_mem i hi] at he
  · change atom (U.erase i) (U.erase i) = 0 at he
    simp [atom] at he
  · intro j hj hn
    have ne : U.erase j ≠ U.erase i := fun hh => Finset.notMem_erase j U
      (hh.symm ▸ Finset.mem_erase.mpr ⟨hn,hj⟩)
    change atom _ _ = _
    simp [atom,ne]

omit [DecidableEq X] in
theorem push_full {z : BinaryChain X}
    (hz : Spanned (fun s => Simplex (Palette P f U) r s ∧ s.card = U.card) z) :
    pushChain f z = 0 ∨ pushChain f z = atom U := by
  classical
  apply hz (fun c => pushChain f c = 0 ∨ pushChain f c = atom U)
  · exact .inl (map_zero _)
  · intro v w hv hw
    rw [map_add]
    rcases hv with a|a <;> rcases hw with b|b <;> simp [a,b,cancelChain]
  · rintro s ⟨hs,e⟩
    rw [push_atom]
    split
    · rename_i hi
      have eq : s.image f = U := by
        apply Finset.eq_of_subset_of_card_le
        · intro i h
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
          exact (hs.1 x hx).2
        · rw [Finset.card_image_of_injOn hi,e]
      exact .inr (congrArg atom eq)
    · exact .inl rfl

theorem colorful_chain (C : Finset I)
    (hall : ∀ S ⊆ C, S.Nonempty →
      ∃ M, Reservoir (Palette P f S) r (S.card - 1) M) (n : ℕ) :
    ∃ K L : BinaryChain I →ₗ[ZMod 2] BinaryChain X,
      ∀ S ⊆ C, S.card = n →
        Spanned (fun s => Simplex (Palette P f S) r s ∧ s.card = S.card) (K (atom S)) ∧
        boundary (K (atom S)) = L (boundary (atom S)) ∧
        pushChain f (K (atom S)) = atom S := by
  classical
  induction n with
  | zero =>
    refine ⟨liftChain (fun _ => atom ∅),0,?_⟩
    intro S _ e
    rw [Finset.card_eq_zero.mp e,lift_atom]
    exact ⟨span_atom (by simp [Simplex]),by simp [boundary_empty],by simp [push_atom]⟩
  | succ n ih =>
    obtain ⟨L,N,hL⟩ := ih
    have step : ∀ S ⊆ C, S.card = n + 1 → ∃ z,
        Spanned (fun s => Simplex (Palette P f S) r s ∧ s.card = S.card) z ∧
        boundary z = L (boundary (atom S)) ∧ pushChain f z = atom S := by
      intro S hs e
      have hn : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨M,hM⟩ := hall S hs hn
      have hh : Spanned (fun T => T ⊆ C ∧ T.card = n) (boundary (atom S)) := by
        rw [boundary_atom]
        apply span_sum
        intro i hi
        exact span_atom ⟨(Finset.erase_subset ..).trans hs,by
          rw [Finset.card_erase_of_mem hi,e]; omega⟩
      have hp : Spanned (fun s => Simplex (Palette P f S) r s ∧ s.card = S.card - 1)
          (L (boundary (atom S))) := by
        rw [boundary_atom,map_sum]
        apply span_sum
        intro i hi
        have eq := Finset.card_erase_of_mem hi
        apply (hL _ ((Finset.erase_subset ..).trans hs) (by omega)).1.weaken
        rintro s ⟨⟨ha,hb⟩,hc⟩
        exact ⟨⟨fun x hx => ⟨(ha x hx).1,(Finset.mem_erase.mp (ha x hx).2).2⟩,hb⟩,hc.trans eq⟩
      have hz : boundary (L (boundary (atom S))) = 0 := by
        have h := hh.eq_on (boundary.comp L) (N.comp boundary)
          (fun T ht => (hL T ht.1 ht.2).2.1)
        simpa only [LinearMap.comp_apply,twice_atom,map_zero] using h
      obtain ⟨z,hz',hd⟩ := fill_cycle hM hp hz
      rw [Nat.sub_add_cancel (Finset.card_pos.mpr hn)] at hz'
      refine ⟨z,hz',hd,?_⟩
      have hu := hh.eq_on ((pushChain f).comp L) LinearMap.id
        (fun T ht => (hL T ht.1 ht.2).2.2)
      have hb := hz'.eq_on ((pushChain f).comp boundary) (boundary.comp (pushChain f))
        (fun t _ => push_boundary f t)
      simp only [LinearMap.comp_apply,LinearMap.id_apply] at hu hb
      rcases push_full hz' with hv|hv
      · rw [hd,hu,hv,map_zero] at hb
        exact (boundary_nonzero hn hb).elim
      · exact hv
    choose! z hz using step
    exact ⟨liftChain z,L,fun S hs e => by rw [lift_atom]; exact hz S hs e⟩

theorem colorful_matching (C : Finset I)
    (hall : ∀ S ⊆ C, S.Nonempty →
      ∃ M, Reservoir (Palette P f S) r (S.card - 1) M) :
    ∃ s, Simplex (Palette P f C) r s ∧ s.card = C.card ∧ Set.InjOn f (↑s : Set X) := by
  classical
  obtain ⟨K,_,hK⟩ := colorful_chain C hall C.card
  obtain ⟨hs,_,eq⟩ := hK C (Finset.Subset.refl _) rfl
  by_contra hn
  have h : pushChain f (K (atom C)) = 0 := by
    apply hs (fun z => pushChain f z = 0)
    · exact map_zero _
    · intro v w hv hw
      rw [map_add,hv,hw,zero_add]
    · rintro s ⟨h,e⟩
      rw [push_atom,ite_eq_right (fun hi => hn ⟨s,h,e,hi⟩)]
  rw [eq] at h
  have := congrArg (fun c : BinaryChain I => c C) h
  simp [atom] at this

end TuzaTriangleTransversal
