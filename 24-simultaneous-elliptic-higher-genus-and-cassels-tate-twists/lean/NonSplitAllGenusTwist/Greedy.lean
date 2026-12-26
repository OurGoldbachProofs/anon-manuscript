import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Endpoint choice with a prescribed common kernel. The index set can be empty. -/
namespace NonSplitAllGenusTwist.Greedy
open Finset
variable {I X : Type}

def intersection (L : I → Bool → X → Prop) (i : I) (x : X) :=
  L i false x ∧ L i true x

def passes (L : I → Bool → X → Prop) (z : I → Bool) (x : X) :=
  ∀ i, L i (z i) x

variable [Fintype I]

theorem optimal (H : X → Prop) (L : I → Bool → X → Prop)
    (B : I → X → X → ZMod 2)
    (total : ∀ x y, H x → H y → ∑ i, B i x y = 0)
    (same : ∀ i b x y, L i b x → L i b y → B i x y = 0)
    (cross : ∀ i x y, L i false x → L i true y → B i x y = 0 →
      L i true x ∨ L i false y) :
    ∃ z : I → Bool, ∀ x, H x → (passes L z x ↔ ∀ i, intersection L i x) := by
  classical
  have step (S : Finset I) : ∃ z : I → Bool, ∀ x, H x →
      (∀ i ∈ S, L i (z i) x) → (∀ i, i ∉ S → intersection L i x) →
      ∀ i, intersection L i x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => false, fun _ _ _ h i => h i (by simp)⟩
    | @insert i S hi ih =>
      obtain ⟨z, hz⟩ := ih
      let P := fun x => H x ∧ (∀ j ∈ S, L j (z j) x) ∧
        ∀ j, j ∉ insert i S → intersection L j x
      have pair : ∀ x y, P x → P y → B i x y = 0 := by
        intro x y hx hy
        have ht := total x y hx.1 hy.1
        rw [sum_eq_single i] at ht
        · exact ht
        · intro j _ hj
          by_cases h : j ∈ S
          · exact same _ _ _ _ (hx.2.1 j h) (hy.2.1 j h)
          have hj' : j ∉ insert i S := by simp [hj, h]
          exact same j false x y (hx.2.2 j hj').1 (hy.2.2 j hj').1
        · simp
      have best : ∃ b, ∀ x, P x → L i b x → intersection L i x := by
        by_cases h : ∀ x, P x → L i false x → L i true x
        · exact ⟨false, fun x hx h0 => ⟨h0, h x hx h0⟩⟩
        push Not at h
        obtain ⟨x, hx, h0, h1⟩ := h
        exact ⟨true, fun y hy h2 =>
          ⟨(cross i x y h0 h2 (pair x y hx hy)).resolve_left h1, h2⟩⟩
      obtain ⟨b, hb⟩ := best
      refine ⟨Function.update z i b, fun x hx hs ht => ?_⟩
      have hr : ∀ j ∈ S, L j (z j) x := by
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simpa [Function.update_of_ne hji] using hs j (mem_insert_of_mem hj)
      refine hz x hx hr (fun j hj => ?_)
      by_cases he : j = i
      · subst j
        exact hb x ⟨hx, hr, ht⟩ (by simpa using hs i (by simp))
      exact ht j (by simp [he, hj])
  obtain ⟨z, hz⟩ := step univ
  refine ⟨z, fun x hx => ⟨fun hp => hz x hx (fun i _ => hp i) (by simp), ?_⟩⟩
  intro ha i
  cases z i
  · exact (ha i).1
  · exact (ha i).2

theorem zero_iff [Zero X] (H : X → Prop) (L : I → Bool → X → Prop)
    (B : I → X → X → ZMod 2)
    (total : ∀ x y, H x → H y → ∑ i, B i x y = 0)
    (same : ∀ i b x y, L i b x → L i b y → B i x y = 0)
    (cross : ∀ i x y, L i false x → L i true y → B i x y = 0 →
      L i true x ∨ L i false y) :
    (∃ z, ∀ x, H x → passes L z x → x = 0) ↔
      ∀ x, H x → (∀ i, intersection L i x) → x = 0 := by
  constructor
  · rintro ⟨z, hz⟩ x hx ha
    apply hz x hx
    intro i
    cases z i
    · exact (ha i).1
    · exact (ha i).2
  · intro h
    obtain ⟨z, hz⟩ := optimal H L B total same cross
    exact ⟨z, fun x hx ha => h x hx ((hz x hx).mp ha)⟩

theorem axes (x y : ZMod 2 × ZMod 2) (hx : x.2 = 0) (hy : y.1 = 0)
    (h : x.1*y.2 + x.2*y.1 = 0) : x.1 = 0 ∨ y.2 = 0 := by
  rw [hx, hy, zero_mul, add_zero] at h
  exact mul_eq_zero.mp h

end NonSplitAllGenusTwist.Greedy
