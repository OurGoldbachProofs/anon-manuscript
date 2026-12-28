import CernySynchronizingAndSpectralDescentSystems.CsaDiameter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {G L P : Type} [Group G] [Fintype G] [CommGroup P]
  [Fintype P] [DecidableEq P] {A : DFA G L}

theorem binary_diameter (π : G →* P) (onto : Function.Surjective π)
    (exp : ∀ x : P, x*x = 1) {d : ℕ} (size : Fintype.card P = 2^d)
    (gen : Subgroup.closure (translationLetters A) = ⊤) :
    ∀ y, ∃ g ∈ ball A d, π g = y := by
  have stage (i : ℕ) (hi : i ≤ d) :
      ∃ T : Finset P, T.card = 2^i ∧ 1 ∈ T ∧
        (∀ x ∈ T, ∀ y ∈ T, x*y ∈ T) ∧ (∀ y ∈ T, ∃ g ∈ ball A i, π g = y) := by
    induction i with
    | zero =>
      refine ⟨{1},by simp,by simp,by simp,?_⟩
      intro y hy
      exact ⟨1,ball_one _ _,(map_one π).trans (Finset.mem_singleton.mp hy).symm⟩
    | succ i ih =>
      obtain ⟨T,hsize,ho,hm,hl⟩ := ih (by omega)
      obtain ⟨a,ha,hout⟩ : ∃ a ∈ translationLetters A, π a ∉ T := by
        by_contra! hc
        have all (y : P) : y ∈ T := by
          obtain ⟨x,rfl⟩ := onto y
          have hx : x ∈ Subgroup.closure (translationLetters A) := by
            rw [gen]; exact Subgroup.mem_top _
          induction hx using Subgroup.closure_induction with
          | mem u hu => exact hc u hu
          | one => rwa [map_one]
          | mul u v _ _ ha hb => rw [map_mul]; exact hm _ ha _ hb
          | inv u _ hu =>
            have inv : (π u)⁻¹ = π u := inv_eq_of_mul_eq_one_right (exp _)
            rwa [map_inv,inv]
        have eq := Finset.eq_univ_of_forall all
        rw [eq,Finset.card_univ,size] at hsize
        exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hi).ne hsize.symm
      let f := fun x => π a * x
      have dis : Disjoint T (T.image f) := by
        apply Finset.disjoint_left.mpr
        intro x hx h
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        apply hout
        have hh := hm _ hx _ hy
        simpa [f,mul_assoc,exp] using hh
      refine ⟨T ∪ T.image f, ?_, Finset.mem_union_left _ ho, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _
          (show Function.Injective f from fun _ _ h => mul_left_cancel h),hsize,pow_succ]
        omega
      · intro x hx y hy
        simp only [Finset.mem_union,Finset.mem_image] at hx hy ⊢
        rcases hx with hx|⟨u,hu,rfl⟩ <;> rcases hy with hy|⟨v,hv,rfl⟩
        · exact Or.inl (hm _ hx _ hy)
        · exact Or.inr ⟨x*v,hm _ hx _ hv,by unfold f; ac_rfl⟩
        · exact Or.inr ⟨u*y,hm _ hu _ hy,by unfold f; ac_rfl⟩
        · have he : f u * f v = π a * π a * (u*v) := by unfold f; ac_rfl
          rw [he,exp,one_mul]
          exact Or.inl (hm _ hu _ hv)
      · intro y hy
        rcases Finset.mem_union.mp hy with h|h
        · obtain ⟨g,hg,he⟩ := hl _ h
          exact ⟨g,ball_mono (Nat.le_succ _) hg,he⟩
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨g,hg,he⟩ := hl x hx
        exact ⟨a*g,ball_mul (letter_ball ha) hg,by rw [map_mul,he]⟩
  obtain ⟨T,hT,_,_,hl⟩ := stage d le_rfl
  rw [(Finset.card_eq_iff_eq_univ _).mp (hT.trans size.symm)] at hl
  exact fun y => hl _ (Finset.mem_univ y)

def CernyGroup (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ {L : Type} (A : DFA G L), Subgroup.closure (translationLetters A) = ⊤ →
    IsSynchronizing A → CernyBound A

theorem binary_quotient_group [Nontrivial P] (π : G →* P) (onto : Function.Surjective π)
    (exp : ∀ x : P, x*x = 1) {d k : ℕ} (size : Fintype.card P = 2^d)
    (hs : Fintype.card G = k * Fintype.card P)
    (hd : 2*(k*(d+1)-1) ≤ 2^d) : CernyGroup G := by
  classical
  intro L B gen h
  have hp : IsPGroup 2 P := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card,size])
  have lift := binary_diameter π onto exp size gen
  exact large_quotient hp π onto (hd.trans_eq size.symm) (lift_diameter gen π lift hs) h

theorem mixed_products [Nontrivial P] (H : Type) [Group H] [Fintype H]
    (exp : ∀ x : P, x*x = 1) {d : ℕ} (size : Fintype.card P = 2^d)
    (hd : 2*(Fintype.card H*(d+1)-1) ≤ 2^d) : CernyGroup (H × P) := by
  exact binary_quotient_group (MonoidHom.snd H P) (fun y => ⟨(1,y),rfl⟩)
    exp size (Fintype.card_prod H P) hd

theorem order_three_times_binary [Nontrivial P] (H : Type) [Group H] [Fintype H]
    (ht : Fintype.card H = 3) (exp : ∀ x : P, x*x = 1)
    {d : ℕ} (size : Fintype.card P = 2^d) (hd : 6 ≤ d) : CernyGroup (H × P) := by
  apply mixed_products H exp size
  rw [ht]
  clear size
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d _ ih => rw [pow_succ]; omega

end CernySynchronizingAndSpectralDescentSystems
