import GraphMatroidUltimateCore.TransRecover

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {g : PlaneMat (ZMod p)} {d : TransParam (ZMod p)}
variable {i j : CubeKey (ZMod p)} {f : FlatMap p}

def transLine (g : PlaneMat K) (q : PlaneForm K) : K :=
  q.1*g.2.1 + q.2.1*(g.2.2.2-g.1) - q.2.2*g.2.2.1

def transComm (g : PlaneMat K) (t : CubeKey K × CubeKey K) : Prop :=
  translationFlag t.1 t.2 ∧ transFrom t.1 t.2 = g ∧ t.2.l = t.1.m + 1 ∧
    transLine g (t.1.l,t.1.m,t.2.m) = g.1 + transDet g

theorem transCommOfConstants (flag : translationFlag i j) (mat : transFrom i j = g)
    (hu : (cubeJoin 0 i j).u = (cubeJoin 0 j i).u)
    (hw : (cubeJoin 0 i j).w = (cubeJoin 0 j i).w) : transComm g (i,j) := by
  subst g
  obtain ⟨hi,ha,hj,hb⟩ := flag
  simp [cubeJoin,cubeOff,hi,hj,ha,hb] at hu hw
  have hm : j.l = i.m + 1 := by linear_combination -hu
  refine ⟨⟨hi,ha,hj,hb⟩,rfl,hm,?_⟩
  simp only [transLine,transDet,transFrom]
  linear_combination hw + i.b.1 * hm

theorem transCommStable (hp : 5 ≤ p) (flag : translationFlag i j)
    (hi : flatStable f i) (hj : flatStable f j) (hf : spreadPattern (pattern f)) :
    transComm (transFrom i j) (i,j) := by
  have e : cubeJoin 0 i j = cubeJoin 0 j i := by
    apply flatRowEq hp hf (flatStableJoin hp hi hj) (flatStableJoin hp hj hi)
    · simp [cubeJoin,add_comm]
    · simp [cubeJoin,flag.1,flag.2.2.1,loc,skew,add_comm]
  exact transCommOfConstants flag rfl (congrArg CubeKey.u e) (congrArg CubeKey.w e)

theorem transRowOrigin (i : CubeKey K) : (cubeRow 0 i (0,0)).2 = i.u := by
  simp [cubeRow,cubeStep]

theorem transColOrigin (i : CubeKey K) : (cubeCol 0 i (0,0)).2 = i.w := by
  simp [cubeCol,cubeStep]

theorem transCommLift (hp : 5 ≤ p) (h : transOK g d) : transComm g (transLift g d) := by
  apply transCommOfConstants (transLiftFlag g d) (transLiftFrom g d)
  · rw [← transRowOrigin,← transRowOrigin (cubeJoin ..),cubeRowJoin hp,cubeRowJoin hp]
    simp only [transLift,transRowAct]
    rw [add_right_comm]
    abel
  · rw [← transColOrigin,← transColOrigin (cubeJoin ..),cubeColJoin hp,cubeColJoin hp]
    simp only [transLift,transColAct hp h]
    rw [add_right_comm]
    abel

theorem transLineWitness (hm : transDet g ≠ 0) (hu : transDet (transPlus g) ≠ 0)
    (hc : transComm g (i,j)) : ∃ q, transLine g q = 1 := by
  by_cases hy : g.2.1 = 0
  · by_cases hw : g.2.2.2-g.1 = 0
    · by_cases hz : g.2.2.1 = 0
      · have hw' := sub_eq_zero.mp hw
        have eq := hc.2.2.2
        simp [transLine,transDet,hy,hz,hw'] at eq
        have hx : g.1 ≠ 0 := by
          intro e
          exact hm (by simp [transDet,e,hy])
        have h1 : g.1 + 1 ≠ 0 := by
          intro e
          exact hu (by simp [transDet,transPlus,hy,e])
        exact False.elim (mul_ne_zero hx h1 (by linear_combination -eq))
      exact ⟨(0,0,-g.2.2.1⁻¹),by simp [transLine,hz]⟩
    exact ⟨(0,(g.2.2.2-g.1)⁻¹,0),by simp [transLine,hw]⟩
  exact ⟨(g.2.1⁻¹,0,0),by simp [transLine,hy]⟩

/-- Translation between parallel affine hyperplanes identifies the free
parameters of commuting keys with those of allowed potentials. -/
def transCode (q : PlaneForm K) (t : CubeKey K × CubeKey K) : TransParam K :=
  ((t.1.l+q.1,t.1.m+q.2.1,t.2.m+q.2.2),(t.1.u,t.1.w),(t.2.u,t.2.w))

theorem transCodeAllowed (hm : transDet g ≠ 0) (hu : transDet (transPlus g) ≠ 0)
    {q : PlaneForm K} (hq : transLine g q = 1 - (g.1+transDet g))
    (t : CubeKey K × CubeKey K) (ht : transComm g t) : transOK g (transCode q t) := by
  refine ⟨?_,hm,hu⟩
  have e := ht.2.2.2
  unfold transLine at e hq
  simp only [transCode]
  linear_combination e + hq

theorem transCodeInj {t v : CubeKey K × CubeKey K} (ht : transComm g t)
    (hv : transComm g v) (q : PlaneForm K) (he : transCode q t = transCode q v) : t = v := by
  have ha := ht.1
  have hb := hv.1
  have hm := ht.2.1.trans hv.2.1.symm
  simp only [transFrom,Prod.ext_iff] at hm
  simp only [transCode,Prod.ext_iff,add_left_inj] at he
  rcases he with ⟨⟨h1,h2,h3⟩,⟨h4,h5⟩,h6,h7⟩
  apply Prod.ext <;> apply (cubeTuple K).injective
  · simp only [cubeTuple,Equiv.coe_fn_mk,ha.1,hb.1,ha.2.1,hb.2.1,h1,h2,h4,h5,
      show t.1.b = v.1.b from Prod.ext hm.1 hm.2.2.1]
  · simp only [cubeTuple,Equiv.coe_fn_mk,ha.2.2.1,hb.2.2.1,ha.2.2.2,hb.2.2.2,ht.2.2.1,
      hv.2.2.1,h2,h3,h6,h7,show t.2.b = v.2.b from Prod.ext hm.2.1 hm.2.2.2]

theorem transLiftOnto (hp : 5 ≤ p) (hm : transDet g ≠ 0) (hu : transDet (transPlus g) ≠ 0)
    (hc : transComm g (i,j)) : ∃ d, transOK g d ∧ transLift g d = (i,j) := by
  obtain ⟨w,hw⟩ := transLineWitness hm hu hc
  let a := 1-(g.1+transDet g)
  let q := (a*w.1,a*w.2.1,a*w.2.2)
  have hq : transLine g q = 1-(g.1+transDet g) := by
    change transLine g q = a
    unfold transLine at hw ⊢
    simp only [q]
    linear_combination a * hw
  let L : {d // transOK g d} → {t // transComm g t} :=
    fun d => ⟨transLift g d.val,transCommLift hp d.property⟩
  let R : {t // transComm g t} → {d // transOK g d} :=
    fun t => ⟨transCode q t.val,transCodeAllowed hm hu hq t.val t.property⟩
  have injL : Injective L := fun d e he => Subtype.ext
    (transLiftInj hp d.property e.property (congrArg Subtype.val he))
  have injR : Injective R := fun t v he => Subtype.ext
    (transCodeInj t.property v.property q (congrArg Subtype.val he))
  obtain ⟨d,hd⟩ := (injL.bijective_of_nat_card_le
    (Nat.card_le_card_of_injective R injR)).surjective ⟨(i,j),hc⟩
  exact ⟨d.val,d.property,congrArg Subtype.val hd⟩

end
end GraphMatroidUltimate
