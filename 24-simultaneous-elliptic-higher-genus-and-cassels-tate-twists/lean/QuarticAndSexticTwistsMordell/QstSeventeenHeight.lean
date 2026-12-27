module
public import QuarticAndSexticTwistsMordell.QstSeventeenShort

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma cAll0 (w : Trio) (hn : cNorm (-9) 39 w = 1) : cOrbit (-9) 39 w := by
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Icc (by norm_num : (0.02549:ℝ) ≤ 0.02550)
    (f := fun t => t^3-(-9)*t^2+39*t-1) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩)
  refine cOrbits (x:=x) (by norm_num at he ⊢; exact he) (by linarith) (by linarith) ?_ (by decide +kernel) w hn
  intro z
  unfold cHeight
  push_cast
  refine cHeightAux (B:=77.95) (C:=3069.9) (l:=-354.08) (u:=-354.06) ?_ ?_ ?_ ?_ ?_ ?_ _ _ _
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · norm_num
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> norm_num

lemma cAll1 (w : Trio) (hn : cNorm (3) 9 w = 1) : cOrbit (3) 9 w := by
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Icc (by norm_num : (0.11537:ℝ) ≤ 0.11538)
    (f := fun t => t^3-(3)*t^2+9*t-1) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩)
  refine cOrbits (x:=x) (by norm_num at he ⊢; exact he) (by linarith) (by linarith) ?_ (by decide +kernel) w hn
  intro z
  unfold cHeight
  push_cast
  refine cHeightAux (B:=16.84) (C:=142.2) (l:=25) (u:=25.01) ?_ ?_ ?_ ?_ ?_ ?_ _ _ _
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · norm_num
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> norm_num

lemma cAll2 (w : Trio) (hn : cNorm (-9) 21 w = 1) : cOrbit (-9) 21 w := by
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Icc (by norm_num : (0.04668:ℝ) ≤ 0.04669)
    (f := fun t => t^3-(-9)*t^2+21*t-1) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩)
  refine cOrbits (x:=x) (by norm_num at he ⊢; exact he) (by linarith) (by linarith) ?_ (by decide +kernel) w hn
  intro z
  unfold cHeight
  push_cast
  refine cHeightAux (B:=42.34) (C:=909.8) (l:=-193.81) (u:=-193.79) ?_ ?_ ?_ ?_ ?_ ?_ _ _ _
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · norm_num
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> norm_num

lemma cAll3 (w : Trio) (hn : cNorm (5) 11 w = 1) : cOrbit (5) 11 w := by
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Icc (by norm_num : (0.09492:ℝ) ≤ 0.09493)
    (f := fun t => t^3-(5)*t^2+11*t-1) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩)
  refine cOrbits (x:=x) (by norm_num at he ⊢; exact he) (by linarith) (by linarith) ?_ (by decide +kernel) w hn
  intro z
  unfold cHeight
  push_cast
  refine cHeightAux (B:=20.57) (C:=213.9) (l:=51.66) (u:=51.68) ?_ ?_ ?_ ?_ ?_ ?_ _ _ _
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · norm_num
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> norm_num

end QuarticAndSexticTwistsMordell
