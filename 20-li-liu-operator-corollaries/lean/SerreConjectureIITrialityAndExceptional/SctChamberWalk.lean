import SerreConjectureIITrialityAndExceptional.SctChambers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

variable (F : Frame)

def Reach (s : List (Fin 8)) (i : Fin 8) (y : Vec) : Prop :=
  ∃ g : Equiv.Perm Root, g ∈ stabilizer F s ∧ (g (base F i)).val = y

theorem advance {s : List (Fin 8)} {i : Fin 8} {x y : Vec} (hx : Reach F s i x)
    (hy : y ∈ candidates F s i) (hxy : dot x y = 4) : Reach F s i y := by
  obtain ⟨g,hg,rfl⟩ := hx
  have h := (candidate F).mp hy
  let x := g (base F i)
  let z : Root := ⟨reflection x.val y,closed x.property h.1⟩
  have e : z.val = x.val - y := by
    change x.val - (dot x.val y / 4) • y = _
    change dot x.val y = 4 at hxy
    rw [hxy,show (4:ℤ)/4 = 1 by decide,one_smul]
  have m : mirror z ∈ stabilizer F s := by
    have dd : F.m ∣ dot z.val F.w := by
      rw [e,← one_smul ℤ y,dotSub,one_mul]
      have l := dvd_sub ((candidate F).mp (necessary F hg i)).2.1 h.2.1
      rw [sub_sub_sub_cancel_right] at l
      exact l
    refine ⟨Subgroup.subset_closure ⟨z,dd,rfl⟩,fun j hj => ?_⟩
    have hh := ((candidate F).mp (necessary F hg i)).2.2 j hj
    apply Subtype.ext
    change reflection (F.v j) z.val = F.v j
    have r : dot (F.v j) z.val = 0 := by
      rw [e,symmetric,← one_smul ℤ y,dotSub,symmetric x.val,symmetric y,one_mul,
        h.2.2 j hj]
      exact sub_eq_zero.mpr hh
    rw [reflection,r,Int.zero_ediv,zero_smul,sub_zero]
  refine ⟨mirror z * g,(stabilizer F s).mul_mem m hg,?_⟩
  change reflection x.val z.val = y
  have r : dot x.val z.val = 4 := by
    change dot x.val y = 4 at hxy
    rw [e,symmetric,← one_smul ℤ y,dotSub,((lattice _).mp x.property).1,symmetric y,hxy]
    decide
  rw [reflection,r,e,show (4:ℤ)/4 = 1 by decide,one_smul,sub_sub_cancel]

def linked (L : List Vec) (y : Vec) : Bool :=
  L.any fun x => dot x y == 4

def cover (C : List Vec) (L : List Vec) : List Vec → Bool
  | [] => C.all fun y => linked L y || decide (y ∈ L)
  | a :: rest => decide (a ∈ C) && linked L a && cover C (a :: L) rest

end SerreConjectureIITrialityAndExceptional.E8
