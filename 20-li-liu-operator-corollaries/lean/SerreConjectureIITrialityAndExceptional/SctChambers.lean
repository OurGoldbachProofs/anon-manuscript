import SerreConjectureIITrialityAndExceptional.SctLatticeGroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

variable (F : Frame)

def base (i : Fin 8) : Root := ⟨F.v i, F.hr i⟩

def stabilizer (s : List (Fin 8)) : Subgroup (Equiv.Perm Root) where
  carrier := {g | g ∈ (regularGroup F.w F.m) ∧ ∀ i ∈ s, g (base F i) = base F i}
  one_mem' := ⟨(regularGroup F.w F.m).one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {f g} hf hg => ⟨(regularGroup F.w F.m).mul_mem hf.1 hg.1, fun i hi => by
    rw [Equiv.Perm.mul_apply, hg.2 i hi, hf.2 i hi]⟩
  inv_mem' := fun {g} hg => ⟨(regularGroup F.w F.m).inv_mem hg.1, fun i hi =>
    g.symm_apply_eq.mpr (hg.2 i hi).symm⟩

def fits (s : List (Fin 8)) (i : Fin 8) (y : Vec) : Bool :=
  decide (F.m ∣ dot y F.w - dot (F.v i) F.w) && s.all fun j => dot (F.v j) y == dot (F.v j) (F.v i)

def candidates (s : List (Fin 8)) (i : Fin 8) := roots.filter (fits F s i)

theorem candidate {s : List (Fin 8)} {i : Fin 8} {y : Vec} :
    y ∈ candidates F s i ↔ IsRoot y ∧ (F.m ∣ dot y F.w - dot (F.v i) F.w) ∧ ∀ j ∈ s, dot (F.v j) y = dot (F.v j) (F.v i) := by
  simp only [candidates, List.mem_filter, membership, fits, List.all_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]

theorem necessary {s : List (Fin 8)} {g : Equiv.Perm Root} (hg : g ∈ stabilizer F s)
    (i : Fin 8) : (g (base F i)).val ∈ candidates F s i := by
  apply (candidate F).mpr
  refine ⟨(g _).property,preservedClass hg.1 _,fun j hj => ?_⟩
  have h := preserves (regular_le _ _ hg.1) (base F j) (base F i)
  rw [hg.2 j hj] at h
  exact h

theorem last : Nat.card (stabilizer F [7,6,5,4,3,2,1,0]) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩,⟨1⟩⟩
  have h (g : stabilizer F [7,6,5,4,3,2,1,0]) (x : Root) : g.val x = x := by
    apply Subtype.ext
    apply F.rigid
    intro j
    have l := preserves (regular_le _ _ g.property.1) (base F j) x
    rw [g.property.2 j (by fin_cases j <;> decide)] at l
    exact l
  intro g f
  exact Subtype.ext (Equiv.ext fun x => (h g x).trans (h f x).symm)

end SerreConjectureIITrialityAndExceptional.E8
