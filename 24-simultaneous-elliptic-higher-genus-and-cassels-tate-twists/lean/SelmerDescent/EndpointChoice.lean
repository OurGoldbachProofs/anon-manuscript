import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.EndpointChoice
open Submodule

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (D W : Submodule K V)

def iso (X : Submodule K V) : Prop := ∀ x ∈ X, ∀ y ∈ X, B x y = 0

def perp (x : V) : Prop := ∀ w ∈ W, B x w = 0 ∧ B w x = 0

lemma not_both (hd : iso B D) (hw : iso B W) (x y : V)
    (hx : perp B W x) (hy : perp B W y) (pair : B x y ≠ 0) :
    x ∉ W ⊔ D ∨ y ∉ W ⊔ D := by
  by_contra! bad
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp bad.1
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sup.mp bad.2
  have a := (hx s hs).1
  have b := (hy u hu).2
  rw [map_add, LinearMap.add_apply, hw _ hu _ hs, zero_add] at a
  exact pair (by rw [map_add B, LinearMap.add_apply, b, map_add, a, hd _ hv _ ht, zero_add, zero_add])

lemma extend {x : V} (hd : Disjoint W D) (h : x ∉ W ⊔ D) :
    Disjoint (W ⊔ K ∙ x) D := by
  rw [Submodule.disjoint_def]
  intro z hz he
  obtain ⟨w,hw,t,ht,rfl⟩ := mem_sup.mp hz
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp ht
  by_cases ha : a = 0
  · simp only [ha, zero_smul, add_zero] at he ⊢
    exact Submodule.disjoint_def.mp hd _ hw he
  · have hm : a • x ∈ W ⊔ D := by
      have h1 : w + a • x ∈ W ⊔ D := mem_sup_right he
      simpa only [add_sub_cancel_left] using (W ⊔ D).sub_mem h1 (mem_sup_left hw)
    exact (h (by simpa only [inv_smul_smul₀ ha] using (W ⊔ D).smul_mem a⁻¹ hm)).elim

lemma one (hd : iso B D) (hw : iso B W) (ind : Disjoint W D)
    (x y : V) (hx : perp B W x) (hy : perp B W y) (pair : B x y ≠ 0) :
    ∃ z, (z = x ∨ z = y) ∧ z ∉ W ∧ Disjoint (W ⊔ K ∙ z) D := by
  rcases not_both B D W hd hw x y hx hy pair with h|h
  · exact ⟨x, Or.inl rfl, fun he => h (mem_sup_left he), extend D W ind h⟩
  · exact ⟨y, Or.inr rfl, fun he => h (mem_sup_left he), extend D W ind h⟩

/-- The next step may use either endpoint. Later pairs are orthogonal
to every possible earlier choice. -/
def ready : List (V × V) → Submodule K V → Prop
  | [], X => iso B X
  | (x,y)::t, X => iso B X ∧ perp B X x ∧ perp B X y ∧ B x y ≠ 0 ∧
      ready t (X ⊔ K ∙ x) ∧ ready t (X ⊔ K ∙ y)

def feasible (Δ : Submodule K V) : List (V × V) → Submodule K V → Prop
  | [], X => Disjoint X Δ
  | (x,y)::t, X => ∃ z, (z = x ∨ z = y) ∧ z ∉ X ∧ feasible Δ t (X ⊔ K ∙ z)

theorem eliminate (hd : iso B D) (pairs : List (V × V)) (h : ready B pairs W) :
    feasible D pairs W ↔ Disjoint W D := by
  induction pairs generalizing W with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [ready] at h
    obtain ⟨hw,hx,hy,hp,ha,hb⟩ := h
    rw [feasible]
    constructor
    · rintro ⟨z,rfl|rfl,_,hh⟩
      · exact Disjoint.mono_left le_sup_left ((ih _ ha).mp hh)
      · exact Disjoint.mono_left le_sup_left ((ih _ hb).mp hh)
    · intro hwd
      obtain ⟨z,hz,hn,he⟩ := one B D W hd hw hwd x y hx hy hp
      refine ⟨z,hz,hn,(ih _ ?_).mpr he⟩
      rcases hz with rfl|rfl
      · exact ha
      · exact hb

end SelmerDescent.EndpointChoice
