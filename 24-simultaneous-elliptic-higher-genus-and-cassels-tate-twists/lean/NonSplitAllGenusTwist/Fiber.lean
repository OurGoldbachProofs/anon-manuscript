import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Fiber
variable {B K A T : Type} [Group B] [Group K] [CommGroup A] [Group T]
  (left : B →* K) (tag : B →* A) (p : K →* T) (r : A →* T)

/-- The restriction to the intersection is the only obstruction. The
kernel condition is the restriction isomorphism over the root field. -/
theorem compatible (onto : Function.Surjective left)
    (res : ∀ x, p (left x) = r (tag x))
    (lift : ∀ a, r a = 1 → ∃ x, left x = 1 ∧ tag x = a) (k : K) (a : A) :
    (∃ b, left b = k ∧ tag b = a) ↔ p k = r a := by
  constructor
  · rintro ⟨b,rfl,rfl⟩
    exact res b
  intro h
  obtain ⟨x,rfl⟩ := onto k
  obtain ⟨y,hy,hy'⟩ := lift (a*(tag x)⁻¹) (by
    rw [map_mul,map_inv,← res,h,mul_inv_cancel])
  exact ⟨y*x,by rw [map_mul,hy,one_mul],by rw [map_mul,hy',inv_mul_cancel_right]⟩

theorem unique_class (inj : Function.Injective (fun b => (left b,tag b)))
    (onto : Function.Surjective left) {x y : B} :
    IsConj x y ↔ IsConj (left x) (left y) ∧ tag x = tag y := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨b,h⟩
    have e := congrArg tag h
    rw [map_mul,map_mul,map_inv,mul_comm (tag b),mul_inv_cancel_right] at e
    exact ⟨⟨left b,by simpa only [map_mul,map_inv] using congrArg left h⟩,e⟩
  rintro ⟨⟨a,h⟩,he⟩
  obtain ⟨b,rfl⟩ := onto a
  refine ⟨b,inj ?_⟩
  simp only [map_mul,map_inv,h,he,mul_comm (tag b),mul_inv_cancel_right]

theorem degree (inj : Function.Injective (fun b => (left b,tag b)))
    [Fintype B] [Fintype K] [Fintype A] (m : ℕ) (ha : Fintype.card A = 4*2^m) :
    Fintype.card B ≤ Fintype.card K * (4*2^m) := by
  simpa [Fintype.card_prod,ha] using Fintype.card_le_of_injective _ inj
end NonSplitAllGenusTwist.Fiber
