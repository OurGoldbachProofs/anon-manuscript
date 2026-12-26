import GraphMatroidUltimateCore.TransSupport
import GraphMatroidUltimateCore.PlaneTotal

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

abbrev TransParam (F : Type) := PlaneForm F × V F × V F

def transOK (g : PlaneMat K) (d : TransParam K) : Prop :=
  planeAllowed d.1.1 d.1.2.1 d.1.2.2 g

def transQ (d : TransParam K) (x : V K) :=
  frequencyQ d.1.1 d.1.2.1 d.1.2.2 d.2.1.1 d.2.1.2 x

/-- The correction to the alternating cocycle gives the product in the
upper triangular coordinates. -/
def transS (g : PlaneMat K) (d : TransParam K) (x : V K) :=
  planeSymbol d.1.1 d.1.2.1 d.1.2.2 d.2.2.1 d.2.2.2 g x + x.1*x.2/2

def transR (g : PlaneMat K) (d : TransParam K) (x : V K) :=
  transS g d x + transQ d (-(planeApply g x))

def transC (g : PlaneMat K) (d : TransParam K) (y : V K) :=
  transS g d y + transQ d y

theorem transQZero (d : TransParam K) : transQ d 0 = 0 := by
  simp [transQ,frequencyQ]

theorem transSZero (g : PlaneMat K) (d : TransParam K) : transS g d 0 = 0 := by
  simp [transS,planeSymbol]

theorem transRZero (g : PlaneMat K) (d : TransParam K) : transR g d 0 = 0 := by
  simp [transR,transApplyZero,transQZero,transSZero]

theorem transCZero (g : PlaneMat K) (d : TransParam K) : transC g d 0 = 0 := by
  simp [transC,transQZero,transSZero]

variable {g : PlaneMat (ZMod p)} {d : TransParam (ZMod p)}

theorem transProduct (hp : 5 ≤ p) (h : transOK g d) (x y : V K) :
    transR g d x + transC g d y + x.1*y.2 =
      transS g d (x+y) + transQ d (y-planeApply g x) := by
  have hn := twoUnit (p:=p) (by omega)
  have e := (planePotentialCriterion (by omega) d.1.1 d.1.2.1 d.1.2.2 d.2.1.1 d.2.1.2
    d.2.2.1 d.2.2.2 g).mpr h.1 x y
  unfold planeResidual at e
  change (_ + transQ d _ + (_ + transQ d _)) - _ + _ - transQ d _ = 0 at e
  have b : x.1*x.2/2+y.1*y.2/2+x.1*y.2-(x+y).1*(x+y).2/2 =
      (x.1*y.2-x.2*y.1)/2 := by
    simp only [Prod.fst_add,Prod.snd_add]
    field_simp
    ring
  unfold transR transC transS
  linear_combination e + b

def transDiff (g : PlaneMat K) (d : TransParam K) (a x : V K) :=
  transR g d (x+a) - transR g d x - transR g d a

set_option maxHeartbeats 1000000 in
theorem transDiffLin (g : PlaneMat K) (d : TransParam K) (a x : V K) :
    transDiff g d a x =
      transDiff g d a (1,0) * x.1 + transDiff g d a (0,1) * x.2 := by
  simp only [transDiff,transR,transS,transQ,planeSymbol,frequencyQ,planeApply,
    Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
  ring

theorem transDiffCol (hp : 5 ≤ p) (h : transOK g d) (a y : V K) :
    transC g d (y+planeApply g a) - transC g d y =
      transDiff g d a y + transC g d (planeApply g a) - a.1*y.2 + y.1*(planeApply g a).2 := by
  have A := transProduct hp h a (y+planeApply g a)
  have B := transProduct hp h 0 y
  have C := transProduct hp h (y+a) (planeApply g a)
  have D := transProduct hp h y 0
  rw [show a+(y+planeApply g a) = y+a+planeApply g a by abel,add_sub_cancel_right] at A
  rw [transRZero,zero_add,zero_add,transApplyZero,sub_zero] at B
  rw [transApplyAdd,show planeApply g a - (planeApply g y + planeApply g a) =
     0-planeApply g y by abel] at C
  rw [transCZero,add_zero,add_zero] at D
  simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add] at A B C D
  unfold transDiff
  linear_combination A - B - C + D

def transMake (g : PlaneMat K) (d : TransParam K) (a : V K) : CubeKey K :=
  ⟨0,transDiff g d a (1,0),transDiff g d a (0,1)-a.1,
    transR g d a,transC g d (planeApply g a),a,planeApply g a⟩

theorem transRowAct (g : PlaneMat K) (d : TransParam K) (a x : V K) (t : K) :
    cubeRow 0 (transMake g d a) (x,t) = (x+a,t+(transR g d (x+a)-transR g d x)) := by
  simp [cubeRow,transMake,cubeStep,loc,skew]
  rw [← transDiffLin]
  unfold transDiff
  abel

theorem transColAct (hp : 5 ≤ p) (h : transOK g d) (a y : V K) (t : K) :
    cubeCol 0 (transMake g d a) (y,t) =
      (y+planeApply g a,t+(transC g d (y+planeApply g a)-transC g d y)) := by
  rw [transDiffCol hp h]
  simp [cubeCol,transMake,cubeStep,loc,skew]
  rw [transDiffLin g d a y]
  ring

def transLift (g : PlaneMat K) (d : TransParam K) : CubeKey K × CubeKey K :=
  (transMake g d (1,0),transMake g d (0,1))

theorem transLiftFlag (g : PlaneMat K) (d : TransParam K) :
    translationFlag (transLift g d).1 (transLift g d).2 := ⟨rfl,rfl,rfl,rfl⟩

theorem transLiftFrom (g : PlaneMat K) (d : TransParam K) :
    transFrom (transLift g d).1 (transLift g d).2 = g := by
  simp [transFrom,transLift,transMake,planeApply]

end
end GraphMatroidUltimate
