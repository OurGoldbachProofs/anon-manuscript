import GraphMatroidZenithCore.CliqueTests

/-! From an ordered list of tests to the linear system, matching and path. -/

namespace GraphMatroidZenith

set_option synthInstance.maxSize 1024

variable {n k q : ℕ} (G : SimpleGraph (Fin n)) [Fact q.Prime]

theorem cliqueHasCopies (hn : 2 ≤ n) (hq : 8*n^2 < q) (i : Fin k) :
    ∃ x y : CliqueSwitch G k q, cliqueSlot G x = i ∧ cliqueSlot G y = i ∧ x ≠ y := by
  have h : n < q := by nlinarith only [hn,hq]
  let a : OutsideTest n k q := (i,⟨↑n,(ZMod.val_natCast_of_lt h).ge⟩)
  refine ⟨.inl (a,⟨0,by omega⟩),.inl (a,⟨1,by omega⟩),rfl,rfl,?_⟩
  simp

theorem cliqueLinear_unique (hn : 2 ≤ n) (hq : 8*n^2 < q) (α : ZMod q) :
    Function.Injective (instantiateSwitches G (k:=k) α) := by
  intro y z h
  funext i
  obtain ⟨x,_,hx,_⟩ := cliqueHasCopies G hn hq i
  have e := congrFun h x
  unfold instantiateSwitches at e
  rw [hx] at e
  exact add_right_cancel e

variable [DecidableRel G.Adj]

abbrev StageOrder (k q : ℕ) [Fact q.Prime] :=
  CliqueStage G k q ≃ Fin (Fintype.card (CliqueStage G k q))

def cliqueOrder (o : StageOrder G k q) :
    SwitchOrder (CliqueSwitch G k q) k (Fintype.card (CliqueStage G k q)) where
  slot := cliqueSlot G
  time := fun i => o (switchStage i)
  side := switchSide
  sameSlot := fun h e => cliqueSlot_stage G h (o.injective e)
  sameSide := fun h e => switchStage_side h (o.injective e)

theorem cliqueStage_size :
    Fintype.card (CliqueStage G k q) ≤ Fintype.card (CliqueSwitch G k q) := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod (Fin 2),Fintype.card_fin]
  omega

theorem cliqueSwitch_size :
    Fintype.card (CliqueSwitch G k q) ≤ (k*q + 2*(k^2*n^2))*(q-1) := by
  have hu : Fintype.card (OutsideTest n k q) ≤ k*q := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (ZMod.card q).le)
  have he : Fintype.card (AbsentTest G k) ≤ k^2*n^2 := by
    apply (Fintype.card_subtype_le _).trans
    simp [Fintype.card_prod,sq]
  rw [Fintype.card_sum,Fintype.card_prod (Fin 2),Fintype.card_fin,
    Fintype.card_prod (OutsideTest n k q),Fintype.card_prod (AbsentTest G k),
    Fintype.card_fin,add_mul, mul_assoc 2]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hu)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he))

theorem cliqueBag_count :
    Fintype.card (SwitchTime (CliqueSwitch G k q) (Fintype.card (CliqueStage G k q))) ≤
      ((k*q + 2*(k^2*n^2))*(q-1))^2 := by
  rw [Fintype.card_lex,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,sq]
  exact Nat.mul_le_mul ((cliqueStage_size G).trans (cliqueSwitch_size G)) (cliqueSwitch_size G)

theorem cliquePrior_ne (hn : 2 ≤ n) (hq : 8*n^2 < q) (o : StageOrder G k q)
    (x : CliqueSwitch G k q) : priorSwitch (cliqueOrder G o) x ≠ x := by
  obtain ⟨y,z,hy,hz,hne⟩ := cliqueHasCopies G hn hq (cliqueSlot G x)
  by_cases he : y = x
  · exact prior_ne _ (priorSwitch_spec _ _) hz (he ▸ hne.symm)
  · exact prior_ne _ (priorSwitch_spec _ _) hy he

noncomputable def cliqueLinear (o : StageOrder G k q) :=
  cycleIncidence (cliqueOrder G o) (ZMod q)

noncomputable def cliqueBoundary (o : StageOrder G k q) (α : ZMod q) :=
  (cliqueLinear G o).mulVec (cliqueShift G α)

theorem cliquePath (o : StageOrder G k q) :
    JointPath (cliqueMatrix G k q) (cliqueLinear G o) (switchBags (cliqueOrder G o)) (2*k+2) := by
  apply switchPath
  intro i j h
  exact congrArg o (testMatrix_support h).1

theorem cliqueLinear_param (o : StageOrder G k q) (α : ZMod q)
    (x : CliqueSwitch G k q → ZMod q) :
    (cliqueLinear G o).mulVec x = cliqueBoundary G o α ↔
      ∃ y : Fin k → ZMod q, x = instantiateSwitches G α y := by
  unfold cliqueBoundary cliqueLinear
  rw [incidence_param]
  exact exists_congr fun _ => funext_iff.symm

end GraphMatroidZenith
