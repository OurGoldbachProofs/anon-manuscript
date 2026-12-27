import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdHeights
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G : Type*} [Group G]

theorem freeCharacter [IsFreeGroup G] (x : G) (hx : x ≠ 1) :
    ∃ f : G →* Multiplicative ℤ, ∃ y, f y ≠ 1 := by
  have h : Nonempty (IsFreeGroup.Generators G) := by
    by_contra n
    have eq : MonoidHom.id G = (1 : G →* G) :=
      IsFreeGroup.ext_hom (fun a => (n ⟨a⟩).elim)
    exact hx (DFunLike.congr_fun eq x)
  obtain ⟨i⟩ := h
  refine ⟨IsFreeGroup.lift (fun _ => Multiplicative.ofAdd 1),IsFreeGroup.of i,?_⟩
  rw [IsFreeGroup.lift_of]
  exact (by decide : Multiplicative.ofAdd (1:ℤ) ≠ 1)

theorem freeSplit [IsFreeGroup G] (A B : Finset G) {a b : G} (ha : a ∈ A) (hb : b ∈ B)
    (hn : ¬onePair A B) : separatesP A B := by
  classical
  let X := fun x : G => a⁻¹*x
  let Y := fun y : G => y*b⁻¹
  let S := X '' (A : Set G) ∪ Y '' (B : Set G)
  let H := Subgroup.closure S
  have ax (x : G) (h : x ∈ A) : X x ∈ H := Subgroup.subset_closure (.inl ⟨x,h,rfl⟩)
  have by' (y : G) (h : y ∈ B) : Y y ∈ H := Subgroup.subset_closure (.inr ⟨y,h,rfl⟩)
  have nz : ∃ z : H, z ≠ 1 := by
    by_contra! q
    apply hn
    refine ⟨a,ha,b,hb,?_⟩
    intro x y mx my _
    have ex : a⁻¹*x = 1 := congrArg Subtype.val (q ⟨_,ax x mx⟩)
    have ey : y*b⁻¹ = 1 := congrArg Subtype.val (q ⟨_,by' y my⟩)
    exact ⟨(inv_mul_eq_one.mp ex).symm,mul_inv_eq_one.mp ey⟩
  obtain ⟨z,hz⟩ := nz
  obtain ⟨φ,t,ht⟩ := freeCharacter z hz
  let d := fun x : G => if h : x ∈ H then (φ ⟨x,h⟩).toAdd else 0
  have eq (w : G) (hw : w ∈ H) : d w = (φ ⟨w,hw⟩).toAdd := dite_eq_left hw
  have id0 : d 1 = 0 := by rw [eq 1 H.one_mem]; exact congrArg Multiplicative.toAdd φ.map_one
  refine ⟨d ∘ X,d ∘ Y,?_,?_⟩
  · by_contra! bad
    have kill (w : G) (hw : w ∈ H) : φ ⟨w,hw⟩ = 1 := by
      induction hw using Subgroup.closure_induction with
      | mem u hu =>
        apply Multiplicative.toAdd.injective
        rw [← eq]
        change d u = 0
        rcases hu with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
        · have h : d (X i) = d (X a) := by
            by_contra n
            exact bad.1 ⟨i,hi,a,ha,n⟩
          simpa [X,id0] using h
        · have h : d (Y i) = d (Y b) := by
            by_contra n
            exact bad.2 ⟨i,hi,b,hb,n⟩
          simpa [Y,id0] using h
      | one => exact φ.map_one
      | mul x y hx hy ix iy => exact (φ.map_mul ⟨x,hx⟩ ⟨y,hy⟩).trans (by rw [ix,iy,one_mul])
      | inv x hx ix => exact (map_inv φ ⟨x,hx⟩).trans (by rw [ix,inv_one])
    exact ht (kill t t.property)
  · intro i hi j hj k hk l hl h
    have e : (⟨X i,ax i hi⟩ : H) * ⟨Y j,by' j hj⟩ = ⟨X k,ax k hk⟩ * ⟨Y l,by' l hl⟩ := by
      apply Subtype.ext
      change a⁻¹*i*(j*b⁻¹) = a⁻¹*k*(l*b⁻¹)
      rw [mul_assoc,← mul_assoc i,h,mul_assoc _ k _,← mul_assoc k]
    simp only [Function.comp_apply, eq _ (ax i hi),eq _ (by' j hj),eq _ (ax k hk),eq _ (by' l hl)]
    exact congrArg Multiplicative.toAdd ((φ.map_mul _ _).symm.trans
      ((congrArg φ e).trans (φ.map_mul _ _)))

theorem freeUP [IsFreeGroup G] : UniqueProds G := by
  have main (n : ℕ) : ∀ A B : Finset G, A.Nonempty → B.Nonempty → A.card+B.card=n → onePair A B := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A B ha hb e
      by_contra hn
      exact hn (maxDescent n A B ha hb e (freeSplit A B ha.choose_spec hb.choose_spec hn) ih)
  exact ⟨fun {A B} a b => main _ A B a b rfl⟩

theorem freeTUP [IsFreeGroup G] : TwoUniqueProds G := by
  let := freeUP (G := G)
  exact groupUPtoTUP

end KaplanskyCharZeroAndTorsionFreeGroupRings
