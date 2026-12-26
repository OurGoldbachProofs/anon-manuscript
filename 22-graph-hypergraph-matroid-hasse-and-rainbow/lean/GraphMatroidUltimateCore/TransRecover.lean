import GraphMatroidUltimateCore.TransPotential

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {g : PlaneMat (ZMod p)} {d e : TransParam (ZMod p)}

theorem transQuadraticRecover (hp : 5 ≤ p) (hq : ∀ x, transQ d x = transQ e x) :
    d.1 = e.1 ∧ d.2.1 = e.2.1 := by
  have h1 := hq (1,0)
  have h2 := hq (-1,0)
  have h3 := hq (0,1)
  have h4 := hq (0,-1)
  have h5 := hq (1,1)
  simp [transQ,frequencyQ] at h1 h2 h3 h4 h5
  have hn := twoUnit (p:=p) (by omega)
  field_simp at h1 h2 h3 h4 h5
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_),Prod.ext ?_ ?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination h1 + h2
  · apply mul_left_cancel₀ hn
    linear_combination h5 - h1 - h3
  · apply mul_left_cancel₀ hn
    linear_combination h3 + h4
  · apply mul_left_cancel₀ hn
    apply mul_left_cancel₀ hn
    linear_combination h1 - h2
  · apply mul_left_cancel₀ hn
    apply mul_left_cancel₀ hn
    linear_combination h3 - h4

theorem transFieldRecover (hp : 5 ≤ p) (hq : ∀ x, transQ d x = transQ e x)
    (hs : ∀ x, transS g d x = transS g e x) : d = e := by
  obtain ⟨hd,hv⟩ := transQuadraticRecover hp hq
  refine Prod.ext hd (Prod.ext hv (Prod.ext ?_ ?_))
  · simpa [transS,planeSymbol,hd] using hs (1,0)
  · simpa [transS,planeSymbol,hd] using hs (0,1)

theorem transProfileRecover (hp : 5 ≤ p) (hd : transOK g d) (he : transOK g e)
    (hr : ∀ x, transR g d x = transR g e x)
    (hc : ∀ x, transC g d x = transC g e x) : d = e := by
  have hs (y : V K) : transS g d y = transS g e y := by
    obtain ⟨x,rfl⟩ := (transApplyBij (transPlus g) hd.2.2).surjective y
    rw [transPlusAct]
    have h := transProduct hp hd x (planeApply g x)
    rw [hr,hc,transProduct hp he,sub_self,transQZero,transQZero,add_zero,add_zero] at h
    exact h.symm
  refine transFieldRecover hp ?_ hs
  intro x
  have h := hc x
  rw [transC,transC,hs] at h
  exact add_left_cancel h

theorem transKeyRecover (hp : 5 ≤ p) (hd : transOK g d) (he : transOK g e)
    (h : transLift g d = transLift g e) :
    ∀ x, transR g d x = transR g e x ∧
      transC g d (planeApply g x) = transC g e (planeApply g x) := by
  have step (a : V K) (ha : transMake g d a = transMake g e a) (x : V K)
      (hx : transR g d x = transR g e x ∧
        transC g d (planeApply g x) = transC g e (planeApply g x)) :
      transR g d (x+a) = transR g e (x+a) ∧
        transC g d (planeApply g (x+a)) = transC g e (planeApply g (x+a)) := by
    have r := transRowAct g d a x 0
    rw [ha,transRowAct,hx.1] at r
    have c := transColAct hp hd a (planeApply g x) 0
    rw [ha,transColAct hp he,hx.2] at c
    rw [transApplyAdd]
    exact ⟨(sub_left_inj.mp (add_left_cancel (congrArg Prod.snd r))).symm,
      (sub_left_inj.mp (add_left_cancel (congrArg Prod.snd c))).symm⟩
  exact transGrid (by simp [transRZero,transCZero,transApplyZero])
    (step _ (congrArg Prod.fst h)) (step _ (congrArg Prod.snd h))

theorem transLiftInj (hp : 5 ≤ p) (hd : transOK g d) (he : transOK g e)
    (h : transLift g d = transLift g e) : d = e := by
  have recov := transKeyRecover hp hd he h
  refine transProfileRecover hp hd he (fun x => (recov x).1) ?_
  intro y
  obtain ⟨x,rfl⟩ := (transApplyBij g hd.2.1).surjective y
  exact (recov x).2

end
end GraphMatroidUltimate
