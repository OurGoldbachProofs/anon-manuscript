module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRoom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem anchored {a : ℝ} (h : ¬ Clear a) :
    ∃ b, Inside a b ∧ (∀ y, Cell b (9/4*y) → Safe y) ∧ Clear b := by
  unfold Clear Safe at h
  push Not at h
  obtain ⟨x,⟨hx,hx'⟩,j,hj,hj'⟩ := h
  by_cases ht : a ≤ (j:ℝ)-1/9
  · refine ⟨9/4*((j:ℝ)-1/9),?_,?_,left_clear j⟩
    · rintro y ⟨hl,hr⟩
      constructor <;> linarith
    · rintro y ⟨hl,hr⟩ k hk
      have h0 : j < k+1 := by exact_mod_cast (by linarith : (j:ℝ) < k+1)
      have h1 : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
      linarith
  · refine ⟨9/4*(j:ℝ),?_,?_,right_clear j⟩
    · rintro y ⟨hl,hr⟩
      constructor <;> linarith
    · rintro y ⟨hl,hr⟩ k hk
      have h0 : j < k := by exact_mod_cast (by linarith : (j:ℝ) < k)
      have h1 : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k from h0)
      linarith

theorem one_cell (a : ℝ) : ∃ b, Inside a b ∧ ∀ y, Cell b (9/4*y) → Safe y := by
  by_cases h : Clear a
  · obtain ⟨b,hb,_⟩ := room a 0
    exact ⟨b,hb,fun y hy => h y (hb y hy)⟩
  obtain ⟨b,hb,hs,_⟩ := anchored h
  exact ⟨b,hb,hs⟩

def Step (a b t : ℝ) : Prop :=
  ∀ y, Cell b (81/16*y) → Cell a y ∧ Safe y ∧ Safe (9/4*y) ∧ y ≠ t

theorem diagonal_step (a t : ℝ) : ∃ b, Step a b t := by
  by_cases h : Clear a
  · obtain ⟨b,hb,ht⟩ := room a t
    obtain ⟨c,hc,hs⟩ := one_cell b
    refine ⟨c,fun y hy => ?_⟩
    rw [show 81/16*y = 9/4*(9/4*y) by ring] at hy
    have h1 := hc _ hy
    exact ⟨hb _ h1,h _ (hb _ h1),hs _ hy,ht _ h1⟩
  obtain ⟨b,hb,hs,hc⟩ := anchored h
  obtain ⟨c,hd,ht⟩ := room b (9/4*t)
  refine ⟨c,fun y hy => ?_⟩
  rw [show 81/16*y = 9/4*(9/4*y) by ring] at hy
  have hv := hd _ hy
  exact ⟨hb _ hv,hs _ hv,hc _ hv,fun he => ht _ hy (by rw [he])⟩

end Iwm
