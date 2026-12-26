import GraphMatroidUltimateCore.TransPotential

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def transNode (R : V K → K) (x : V K) (i : K) : Point K := (x,i+R x)

theorem transNodeInj (R : V K → K) {x y : V K} {i j : K}
    (e : transNode R x i = transNode R y j) : x = y ∧ i = j := by
  obtain rfl : x = y := congrArg Prod.fst e
  exact ⟨rfl,add_right_cancel (congrArg Prod.snd e)⟩

theorem transNodeOnto (R : V K → K) (a : Point K) : ∃ x i, transNode R x i = a :=
  ⟨a.1,a.2-R a.1,Prod.ext rfl (sub_add_cancel ..)⟩

def transFormula (R C : V K → K) (g : PlaneMat K) (Y : K → V K)
    (π : K → K) (F : Point K → Point K) : Prop :=
  ∀ x i, F (transNode R x i) = transNode C (planeApply g x + Y i) (π i)

variable {g : PlaneMat (ZMod p)} {d : TransParam (ZMod p)}
variable {R C : V (ZMod p) → ZMod p} {Y : ZMod p → V (ZMod p)}
variable {π σ : ZMod p → ZMod p} {F : Point (ZMod p) → Point (ZMod p)}
variable {f : FlatMap p}

theorem transFormulaInj (h : transFormula R C g Y π F) (hg : transDet g ≠ 0)
    (hi : Injective π) : Injective F := by
  intro a b e
  obtain ⟨x,i,rfl⟩ := transNodeOnto R a
  obtain ⟨y,j,rfl⟩ := transNodeOnto R b
  rw [h,h] at e
  obtain ⟨he,hu⟩ := transNodeInj C e
  obtain rfl := hi hu
  rw [(transApplyBij g hg).injective (add_right_cancel he)]

theorem transFormulaPerm (h : transFormula R C g Y π F) (hi : Injective F) : Bijective π := by
  apply Finite.surjective_iff_bijective.mp
  intro j
  obtain ⟨a,ha⟩ := (Finite.injective_iff_bijective.mp hi).surjective (transNode C 0 j)
  obtain ⟨x,i,rfl⟩ := transNodeOnto R a
  rw [h] at ha
  exact ⟨i,(transNodeInj C ha).2⟩

theorem transFormulaGraph (h : transFormula R C g Y π f.val) :
    transGraph (pattern f) g Y := by
  intro x y
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r-R x,?_⟩
    have e := congrArg Prod.fst (h x (r-R x))
    simpa only [transNode,sub_add_cancel,hr] using e.symm
  · rintro ⟨r,rfl⟩
    exact ⟨r+R x,congrArg Prod.fst (h x r)⟩

theorem transFormulaSymbol (hp : 5 ≤ p) (hd : transOK g d)
    (h : transFormula (transR g d) (transC g d) g Y π F)
    (he : ∀ i, transQ d (Y i) = σ i - π i - i) :
    transFormula (transR g d) (transS g d) (transPlus g) Y σ
      (fun a => op (factor 0 0) a (F a)) := by
  intro x i
  dsimp only
  rw [h,transPlusAct,add_assoc]
  refine Prod.ext rfl ?_
  have e := transProduct hp hd x (planeApply g x + Y i)
  rw [add_sub_cancel_left,he i] at e
  simp only [transNode,op,factor,zero_mul,add_zero]
  linear_combination e

theorem transNodeRow (g : PlaneMat K) (d : TransParam K) (a x : V K) (i : K) :
    cubeRow 0 (transMake g d a) (transNode (transR g d) x i) =
      transNode (transR g d) (x+a) i := by
  unfold transNode
  rw [transRowAct]
  exact Prod.ext rfl (by dsimp; abel)

theorem transNodeCol (hp : 5 ≤ p) (hd : transOK g d) (a y : V K) (j : K) :
    cubeCol 0 (transMake g d a) (transNode (transC g d) y j) =
      transNode (transC g d) (y+planeApply g a) j := by
  unfold transNode
  rw [transColAct hp hd]
  exact Prod.ext rfl (by dsimp; abel)

theorem transFormulaStable (hp : 5 ≤ p) (hd : transOK g d)
    (h : transFormula (transR g d) (transC g d) g Y π f.val) (a : V K) :
    flatStable f (transMake g d a) := by
  intro t
  obtain ⟨x,i,rfl⟩ := transNodeOnto (transR g d) t
  rw [transNodeRow,h,h,transNodeCol hp hd,transApplyAdd,add_right_comm]

theorem transStableFormula (hp : 5 ≤ p) (hd : transOK g d)
    (he : flatStable f (transLift g d).1) (hf : flatStable f (transLift g d).2) :
    ∃ Y π, transFormula (transR g d) (transC g d) g Y π f.val := by
  let Y := fun i : K => (f.val (0,i)).1
  let π := fun i : K => (f.val (0,i)).2 - transC g d (Y i)
  let P := fun x => ∀ i, f.val (transNode (transR g d) x i) =
    transNode (transC g d) (planeApply g x + Y i) (π i)
  have step (a : V K) (ha : flatStable f (transMake g d a)) (x : V K) (h : P x) : P (x+a) := by
    intro i
    rw [← transNodeRow,ha,h,transNodeCol hp hd,transApplyAdd,add_right_comm]
  refine ⟨Y,π,transGrid (P := P) ?_ (step _ he) (step _ hf)⟩
  intro i
  simp [transNode,transRZero,transApplyZero,π,Y]

abbrev TransSel (p : ℕ) := FrequencyPair p × (ZMod p → V (ZMod p))
def transGood (d : TransParam K) (t : TransSel p) : Prop :=
  (∀ i, transQ d (t.2 i) = frequencyWord t.1 i) ∧ frequencySpanning t.2

def transRealizes (g : PlaneMat K) (d : TransParam K) (t : TransSel p) (f : FlatMap p) :=
  transFormula (transR g d) (transC g d) g t.2 t.1.1 f.val

theorem transRead (hp : 5 ≤ p) (hd : transOK g d)
    (he : flatStable f (transLift g d).1) (hf : flatStable f (transLift g d).2)
    (hs : spreadPattern (pattern f)) :
    ∃ t, transGood d t ∧ transRealizes g d t f := by
  obtain ⟨Y,π,h⟩ := transStableFormula hp hd he hf
  let σ := fun i => transQ d (Y i) + π i + i
  have hw (i : K) : transQ d (Y i) = σ i - π i - i := by unfold σ; abel
  have b := transFormulaPerm h f.property.1
  have c := transFormulaPerm (transFormulaSymbol hp hd h hw) f.property.2
  exact ⟨((Equiv.ofBijective π b,Equiv.ofBijective σ c),Y),
    ⟨hw,(transSpread hd.2.1 hd.2.2 (transFormulaGraph h)).mp hs⟩,h⟩

theorem transWrite (hp : 5 ≤ p) (hd : transOK g d) (t : TransSel p) (ht : transGood d t) :
    ∃ f, transRealizes g d t f ∧ flatStable f (transLift g d).1 ∧
      flatStable f (transLift g d).2 ∧ spreadPattern (pattern f) := by
  let F := fun a : Point K =>
    let i := a.2 - transR g d a.1
    transNode (transC g d) (planeApply g a.1 + t.2 i) (t.1.1 i)
  have h : transFormula (transR g d) (transC g d) g t.2 t.1.1 F := by
    intro x i
    simp [F,transNode]
  let f : FlatMap p := ⟨F,transFormulaInj h hd.2.1 t.1.1.injective,
    transFormulaInj (transFormulaSymbol hp hd h (σ := t.1.2) ht.1) hd.2.2 t.1.2.injective⟩
  have hr : transRealizes g d t f := h
  exact ⟨f,hr,transFormulaStable (f:=f) hp hd hr _,transFormulaStable (f:=f) hp hd hr _,
    (transSpread hd.2.1 hd.2.2 (transFormulaGraph (f:=f) hr)).mpr ht.2⟩

theorem transRealizesUnique {t : TransSel p} {f' : FlatMap p}
    (h : transRealizes g d t f) (h' : transRealizes g d t f') : f = f' := by
  refine Subtype.ext (funext fun a => ?_)
  obtain ⟨x,i,rfl⟩ := transNodeOnto (transR g d) a
  exact (h x i).trans (h' x i).symm

theorem transSelectorUnique {t v : TransSel p} (ht : transGood d t) (hv : transGood d v)
    (h : transRealizes g d t f) (h' : transRealizes g d v f) : t = v := by
  have e (i : K) := transNodeInj _ ((h 0 i).symm.trans (h' 0 i))
  have ha (i : K) := add_left_cancel (e i).1
  have hb (i : K) := (e i).2
  refine Prod.ext (Prod.ext (Equiv.ext hb) (Equiv.ext ?_)) (funext ha)
  intro i
  have hc := (ht.1 i).symm.trans ((congrArg (transQ d) (ha i)).trans (hv.1 i))
  unfold frequencyWord at hc
  rw [hb i] at hc
  exact sub_left_inj.mp (sub_left_inj.mp hc)

end
end GraphMatroidUltimate
