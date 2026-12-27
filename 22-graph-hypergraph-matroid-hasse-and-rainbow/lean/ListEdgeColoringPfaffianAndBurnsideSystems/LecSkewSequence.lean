import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewIncidence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {V E : Type} {m d : ℕ} (J : Slots m ≃ V) (I : Sign.Flags E V d)

def target (e : E) (b : Bool) : Slots m := J.symm (I (e,b)).1

def sequence (z : Sign.Matching I × Equiv.Perm (Fin m)) (i : Fin m) : E :=
  (Sign.enumerate J z.1.property (z.2 i)).val

variable [DecidableEq E]

theorem sequence_image (z : Sign.Matching I × Equiv.Perm (Fin m)) :
    Finset.univ.image (sequence J I z) = z.1.val := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (Sign.enumerate J z.1.property (z.2 i)).property
  intro h
  obtain ⟨i,hi⟩ := (z.2.trans (Sign.enumerate J z.1.property)).surjective ⟨e,h⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

theorem sequence_inj : Function.Injective (sequence J I) := by
  rintro ⟨s,σ⟩ ⟨t,τ⟩ h
  have he : s = t := by
    apply Subtype.ext
    rw [← show Finset.univ.image (sequence J I (s,σ)) = s.val from sequence_image J I _,
      ← show Finset.univ.image (sequence J I (t,τ)) = t.val from sequence_image J I _, h]
  subst t
  exact Prod.ext rfl (Equiv.ext fun i =>
    (Sign.enumerate J s.property).injective (Subtype.ext (congrFun h i)))

def imageEquiv (r : Fin m → E) (h : Function.Injective r) :
    Fin m ≃ ↥(Finset.univ.image r) := by
  refine Equiv.ofBijective (fun i => ⟨r i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ he => h (congrArg Subtype.val he),?_⟩
  rintro ⟨e,he⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
  exact ⟨i,Subtype.ext hi⟩

theorem in_sequence (r : Fin m → E) (h : Function.Bijective (endpoints (target J I) r)) :
    ∃ z, sequence J I z = r := by
  have hi : Function.Injective r := by
    intro i j hij
    apply (fun he : (i,false) = (j,false) => (Prod.mk.inj he).1)
    apply h.1
    exact congrArg (fun e => target J I e false) hij
  let ρ := imageEquiv r hi
  let π := Equiv.prodCongr ρ (Equiv.refl Bool)
  let s := Finset.univ.image r
  have hp : Sign.Perfect I s := by
    have he : Sign.endpoints I s =
        J ∘ endpoints (target J I) r ∘ π.symm := by
      funext z
      obtain ⟨⟨i,b⟩,rfl⟩ := π.surjective z
      rw [Function.comp_apply, Function.comp_apply, π.symm_apply_apply]
      change (I (r i,b)).1 = J (J.symm (I (r i,b)).1)
      rw [J.apply_symm_apply]
    rw [Sign.Perfect, he]
    exact J.bijective.comp (h.comp π.symm.bijective)
  refine ⟨(⟨s,hp⟩,ρ.trans (Sign.enumerate J hp).symm),?_⟩
  funext i
  change (Sign.enumerate J hp ((Sign.enumerate J hp).symm (ρ i))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

variable {R : Type} [CommRing R] [Fintype V] [DecidableEq V]

omit [DecidableEq E] in
theorem sequence_sign (s : Sign.Matching I) (σ : Equiv.Perm (Fin m)) :
    parityOf R (endpoints (target J I) (sequence J I (s,σ))) =
      Sign.signIn R (Sign.pfSign J s.property) := by
  let ρ := σ.trans (Sign.enumerate J s.property)
  let P := (J.symm.trans (Equiv.prodCongr ρ (Equiv.refl Bool))).trans
    (Equiv.ofBijective _ s.property)
  have he : endpoints (target J I) (sequence J I (s,σ)) = ⇑(J.symm.permCongr P) := by
    funext ⟨i,b⟩
    rw [Equiv.permCongr_apply, Equiv.symm_symm]
    unfold P
    rw [Equiv.trans_apply, Equiv.trans_apply, J.symm_apply_apply]
    rfl
  rw [he, parity_of_perm, Equiv.Perm.sign_permCongr, Sign.pfSign_from_order J s.property ρ]

end Lec.Skew

