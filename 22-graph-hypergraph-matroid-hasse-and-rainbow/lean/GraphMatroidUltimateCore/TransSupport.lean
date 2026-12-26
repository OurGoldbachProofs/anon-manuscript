import GraphMatroidUltimateCore.TransLinear
import GraphMatroidUltimateCore.FlatBasic

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def transFrom (i j : CubeKey K) : PlaneMat K := (i.b.1,j.b.1,i.b.2,j.b.2)

theorem transFirst (i j : CubeKey K) : planeApply (transFrom i j) (1,0) = i.b := by
  simp [transFrom,planeApply]

theorem transSecond (i j : CubeKey K) : planeApply (transFrom i j) (0,1) = j.b := by
  simp [transFrom,planeApply]

variable {i j : CubeKey (ZMod p)} {f : FlatMap p}

theorem transStableAll (hp : 5 ≤ p) (flag : translationFlag i j)
    (hi : flatStable f i) (hj : flatStable f j) :
    ∀ x, ∃ k, flatStable f k ∧ k.h = 0 ∧ k.a = x ∧ k.b = planeApply (transFrom i j) x := by
  let g := transFrom i j
  let P := fun x => ∃ k, flatStable f k ∧ k.h = 0 ∧ k.a = x ∧ k.b = planeApply g x
  have step (d : CubeKey K) (hd : flatStable f d) (hh : d.h = 0)
      (hb : d.b = planeApply g d.a) (x : V K) (hx : P x) : P (x + d.a) := by
    obtain ⟨k,hk,hz,ha,hb'⟩ := hx
    exact ⟨cubeJoin 0 d k,flatStableJoin hp hd hk,by simp [cubeJoin,hz,hh],
      by simp [cubeJoin,loc,skew,hh,ha],
      by simp [cubeJoin,loc,skew,hh,hb',hb,transApplyAdd]⟩
  refine transGrid (P := P) ⟨cubeId K,flatStableId f,rfl,rfl,(transApplyZero g).symm⟩ ?_ ?_
  · rw [← flag.2.1]
    exact step i hi flag.1 (by rw [flag.2.1]; exact (transFirst i j).symm)
  · rw [← flag.2.2.2]
    exact step j hj flag.2.2.1 (by rw [flag.2.2.2]; exact (transSecond i j).symm)

theorem transStableDet (hp : 5 ≤ p) (flag : translationFlag i j)
    (hi : flatStable f i) (hj : flatStable f j) (hf : spreadPattern (pattern f)) :
    transDet (transFrom i j) ≠ 0 ∧ transDet (transPlus (transFrom i j)) ≠ 0 := by
  constructor
  · apply transRegular
    intro x hx
    obtain ⟨k,hk,hz,ha,hb⟩ := transStableAll hp flag hi hj x
    rw [← ha,flatNoCol hp f hf k hk hz (hb.trans hx)]
    rfl
  · apply transRegular
    intro x hx
    obtain ⟨k,hk,hz,ha,hb⟩ := transStableAll hp flag hi hj x
    rw [transPlusAct,← hb,← ha] at hx
    rw [← ha,flatNoSym hp f hf k hk hz hx]
    rfl

def transGraph (s : Pattern K) (g : PlaneMat K) (Y : K → V K) : Prop :=
  ∀ x y, s x y ↔ ∃ r, planeApply g x + Y r = y

theorem transSpread {g : PlaneMat K} {Y : K → V K} {s : Pattern K}
    (hg : transDet g ≠ 0) (hu : transDet (transPlus g) ≠ 0)
    (graph : transGraph s g Y) : spreadPattern s ↔ frequencySpanning Y := by
  rw [transSpanIff]
  constructor
  · intro h d hd
    obtain ⟨x,y,z,hy,hz,ne⟩ := (h d hd).1
    obtain ⟨r,rfl⟩ := (graph x y).mp hy
    obtain ⟨t,rfl⟩ := (graph x z).mp hz
    exact ⟨r,t,fun e => ne (by rw [transDotAdd,transDotAdd d _ (Y t),e])⟩
  · intro h d hd
    have sp := (transSpanIff Y).mpr h
    refine ⟨?_,?_,?_⟩
    · obtain ⟨r,t,ne⟩ := h d hd
      exact ⟨0,Y r,Y t,(graph _ _).mpr ⟨r,by simp [transApplyZero]⟩,
        (graph _ _).mpr ⟨t,by simp [transApplyZero]⟩,ne⟩
    · obtain ⟨x,y,r,t,hx,hy,ne⟩ := transCross g hg Y sp d hd
      exact ⟨0,x,y,(graph _ _).mpr ⟨r,hx⟩,(graph _ _).mpr ⟨t,hy⟩,ne⟩
    · obtain ⟨x,y,r,t,hx,hy,ne⟩ := transCross (transPlus g) hu Y sp d hd
      have e (a : V K) (b : K) (eq : planeApply (transPlus g) a + Y b = 0) :
          s a (0-a) := by
        rw [transPlusAct,add_assoc] at eq
        exact (graph _ _).mpr ⟨b,by rw [← eq,add_sub_cancel_left]⟩
      exact ⟨0,x,y,e x r hx,e y t hy,ne⟩

end
end GraphMatroidUltimate
