module
public import QuarticDelPezzoTwoGroupClosure.QdtPencil

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

abbrev Five := Fin 5 → Bit

def difference (p : Equiv.Perm (Fin 5)) : Five →ₗ[Bit] Five where
  toFun x := fun i => x (p i) - x i
  map_add' := by intros; ext i; simp; abel
  map_smul' := by intros; ext i; simp [mul_sub]

def lineFixed (p : Equiv.Perm (Fin 5)) (s : Five) : Prop :=
  ∃ x : Five, (∑ i, x i) = 0 ∧ ∀ i, x (p i) = x i + s i

theorem even_fixed (p : Equiv.Perm (Fin 5)) (s : Five) :
    lineFixed p s ↔ s ∈ (difference p).range := by
  constructor
  · rintro ⟨x,_,h⟩
    exact ⟨x,funext fun i => by change x (p i) - x i = _; rw [h,add_sub_cancel_left]⟩
  · rintro ⟨x,rfl⟩
    let a := ∑ i, x i
    refine ⟨fun i => x i + a,?_,?_⟩
    · have h : 5 • a = (5 : Bit) * a := by simp [nsmul_eq_mul]
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,h,
        show (5 : Bit) = 1 by decide, one_mul]
      exact CharTwo.add_self_eq_zero a
    · intro i
      change x (p i) + a = x i + a + (x (p i) - x i)
      abel

theorem invariant_dual (p : Equiv.Perm (Fin 5)) (s : Five) :
    lineFixed p s ↔ ∀ l : Five →ₗ[Bit] Bit,
      (∀ x, l (difference p x) = 0) → l s = 0 := by
  rw [even_fixed]
  constructor
  · rintro ⟨x,rfl⟩ l h
    exact h x
  · intro h
    let W := (difference p).range
    by_contra no
    have ne : W.mkQ s ≠ 0 := fun h' => no (by
      change s ∈ W
      rw [← Submodule.ker_mkQ W]
      exact h')
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one Bit ne
    have hx : ∀ x, (f.comp W.mkQ) (difference p x) = 0 := by
      intro x
      have hz : W.mkQ (difference p x) = 0 := by
        rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
        exact ⟨x,rfl⟩
      rw [LinearMap.comp_apply,hz,map_zero]
    exact one_ne_zero (hf.symm.trans (h _ hx))

theorem unramified_test {H : Type} [AddCommGroup H] [Module Bit H]
    (p : Equiv.Perm (Fin 5)) (s : Five)
    (u : Five →ₗ[Bit] H) (ram : Submodule Bit H)
    (even : ∑ i, s i = 0)
    (quot : ∀ x, (∑ i, x i) = 0 → (u x = 0 ↔ x ∈ (difference p).range)) (trans : Disjoint u.range ram) :
    u s ∈ ram ↔ lineFixed p s := by
  rw [even_fixed,← quot s even]
  exact ⟨fun h => (Submodule.disjoint_def.mp trans) (u s) ⟨s,rfl⟩ h,
    fun h => h.symm ▸ ram.zero_mem⟩

theorem single_sheet_fails : ∃ s : Five, (∑ i, s i) = 0 ∧ s 2 = 0 ∧
    ¬ lineFixed (Equiv.refl _) s := by
  refine ⟨![1,1,0,0,0],by decide,rfl,?_⟩
  rintro ⟨x,_,h⟩
  have q : x 0 = x 0 + 1 := h 0
  exact zero_ne_one (add_left_cancel ((add_zero (x 0)).trans q))

end Qdt
