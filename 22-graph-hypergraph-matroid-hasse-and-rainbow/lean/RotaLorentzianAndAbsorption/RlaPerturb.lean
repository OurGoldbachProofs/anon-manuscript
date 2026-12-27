import RotaLorentzianAndAbsorption.RlaBalance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {E : Type} [DecidableEq E] [Fintype E] (M : RankMat E)
variable {J : Type} [DecidableEq J] (f : E → J)

def Feasible (x : E → ℚ) : Prop :=
  Admissible M x ∧ ∀ j, ∑ e ∈ fibre f j, x e = 1

def Direction (x d : E → ℚ) : Prop :=
  d ≠ 0 ∧ (∀ j, ∑ e ∈ fibre f j, d e = 0) ∧ ∀ S, Tight M x S → ∑ e ∈ S, d e = 0

def shift (x d : E → ℚ) (t : ℚ) (e : E) : ℚ := x e + t * d e

noncomputable def loose (x : E → ℚ) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter fun S => ¬ Tight M x S

variable {x d : E → ℚ}

omit [DecidableEq E] in
theorem looseMem (S : Finset E) :
    S ∈ loose M x ↔ ¬ Tight M x S := by
  classical
  simp [loose]

theorem directionExists (hx : Feasible M f x) (hne : (parts x).Nonempty) :
    ∃ d, Direction M f x d := by
  obtain ⟨d,hd,hrow,hbin⟩ := balance x f (bin M x)
    (fun e => ⟨1,by rw [hx.2]; simp⟩) (binMass M hx.1) hne
  refine ⟨d,hd,hrow,fun S hs => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image (bin M x))
    (fun e (he : e ∈ S) => Finset.mem_image_of_mem (bin M x) he) d]
  apply Finset.sum_eq_zero
  intro B hB
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hB
  have heq : (S.filter fun a => bin M x a = bin M x e) = fibre (bin M x) (bin M x e) := by
    ext a
    simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.2, fun h =>
      ⟨(binMem M x e a).mp ((sameBin M hx.1 e a).mp h).1 S hs he,h⟩⟩
  rw [heq,hbin]

omit [DecidableEq E] in
theorem reverseDir (h : Direction M f x d) : Direction M f x (-d) := by
  refine ⟨neg_ne_zero.mpr h.1, fun j => ?_, fun S hs => ?_⟩
  · simp [Finset.sum_neg_distrib,h.2.1]
  simp [Finset.sum_neg_distrib,h.2.2 S hs]

omit [DecidableEq E] [Fintype E] in
theorem sumShift (x d : E → ℚ) (t : ℚ) (S : Finset E) :
    ∑ e ∈ S, shift x d t e = ∑ e ∈ S, x e + t * ∑ e ∈ S, d e := by
  simp [shift, Finset.sum_add_distrib, Finset.mul_sum]

theorem positiveSide (hx : Feasible M f x) (h : Direction M f x d) :
    ∃ S : Finset E, 0 < ∑ e ∈ S, d e := by
  by_contra! hn
  apply h.1
  funext e
  have hs := hn {e}
  rw [Finset.sum_singleton] at hs
  have he := Finset.sum_erase_add Finset.univ d (Finset.mem_univ e)
  rw [h.2.2 _ hx.1.1] at he
  change d e = 0
  linarith only [hn (Finset.univ.erase e),hs,he]

theorem hitBoundary (hx : Feasible M f x) (h : Direction M f x d) :
    ∃ t : ℚ, 0 < t ∧ Feasible M f (shift x d t) ∧ loose M (shift x d t) ⊂ loose M x := by
  let R := (Finset.univ : Finset (Finset E)).filter fun S => 0 < ∑ e ∈ S, d e
  let ratio : Finset E → ℚ := fun S => ((M.r S : ℚ) - ∑ e ∈ S, x e) / ∑ e ∈ S, d e
  obtain ⟨T,ht⟩ := positiveSide M f hx h
  obtain ⟨A,ha,hmin⟩ := Finset.exists_min_image R ratio
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hpos := (Finset.mem_filter.mp ha).2
  have hnt : ¬ Tight M x A := fun he => hpos.ne' (h.2.2 _ he)
  have hrat : 0 < ratio A := div_pos (sub_pos.mpr (lt_of_le_of_ne (hx.1.2 A) hnt)) hpos
  have hstay : ∀ S, Tight M x S → Tight M (shift x d (ratio A)) S := by
    intro S hs
    unfold Tight
    rw [sumShift,h.2.2 S hs,mul_zero,add_zero]
    exact hs
  have he : Tight M (shift x d (ratio A)) A := by
    unfold Tight
    rw [sumShift]
    dsimp only [ratio]
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  refine ⟨ratio A,hrat,⟨⟨hstay _ hx.1.1,fun S => ?_⟩,fun j => ?_⟩,?_,?_⟩
  · rw [sumShift]
    by_cases hh : 0 < ∑ e ∈ S, d e
    · have hle := (le_div_iff₀ hh).mp (hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
      linarith only [hle]
    have hmul := mul_nonpos_of_nonneg_of_nonpos hrat.le (le_of_not_gt hh)
    exact (add_le_of_nonpos_right hmul).trans (hx.1.2 S)
  · rw [sumShift,hx.2 j,h.2.1 j,mul_zero,add_zero]
  · intro S hs
    exact (looseMem M S).mpr fun h₀ => (looseMem M _).mp hs (hstay _ h₀)
  exact fun hs => (looseMem M A).mp (hs ((looseMem M A).mpr hnt)) he

end RotaLorentzianAndAbsorption
