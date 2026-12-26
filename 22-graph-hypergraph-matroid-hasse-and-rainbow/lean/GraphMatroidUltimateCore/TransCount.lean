import GraphMatroidUltimateCore.TransCommute
import GraphMatroidUltimateCore.TransOrbits

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

abbrev TransWorld (p : ℕ) [Fact p.Prime] :=
  {z : TransParam (ZMod p) × PlaneMat (ZMod p) × TransSel p //
    transOK z.2.1 z.1 ∧ transGood z.1 z.2.2}

abbrev TransRecord (p : ℕ) [Fact p.Prime] :=
  {t : FlatRecord p // translationFlag t.1 t.2.1 ∧ flatStable t.2.2 t.1 ∧
    flatStable t.2.2 t.2.1 ∧ spreadPattern (pattern t.2.2)}

def transMatches (z : TransWorld p) (t : TransRecord p) : Prop :=
  transLift z.val.2.1 z.val.1 = (t.val.1,t.val.2.1) ∧
    transRealizes z.val.2.1 z.val.1 z.val.2.2 t.val.2.2

theorem transForward (hp : 5 ≤ p) (z : TransWorld p) : ∃ t, transMatches z t := by
  obtain ⟨⟨d,g,s⟩,hd,hs⟩ := z
  obtain ⟨f,hf,he,hj,h⟩ := transWrite hp hd s hs
  exact ⟨⟨((transLift g d).1,(transLift g d).2,f),transLiftFlag g d,he,hj,h⟩,rfl,hf⟩

theorem transBackward (hp : 5 ≤ p) (t : TransRecord p) : ∃ z, transMatches z t := by
  obtain ⟨⟨i,j,f⟩,flag,hi,hj,hf⟩ := t
  obtain ⟨hm,hu⟩ := transStableDet hp flag hi hj hf
  obtain ⟨d,hd,e⟩ := transLiftOnto hp hm hu (transCommStable hp flag hi hj hf)
  obtain ⟨s,hs,hr⟩ := transRead (f:=f) hp hd (by rw [e]; exact hi) (by rw [e]; exact hj) hf
  exact ⟨⟨(d,transFrom i j,s),hd,hs⟩,e,hr⟩

theorem transWorldUnique (hp : 5 ≤ p) {z w : TransWorld p} {t : TransRecord p}
    (hz : transMatches z t) (hw : transMatches w t) : z = w := by
  obtain ⟨⟨d,g,s⟩,hd,hs⟩ := z
  obtain ⟨⟨e,m,r⟩,he,hr⟩ := w
  have h : transLift g d = transLift m e := hz.1.trans hw.1.symm
  obtain rfl : g = m := by rw [← transLiftFrom g d,h,transLiftFrom]
  obtain rfl := transLiftInj hp hd he h
  obtain rfl := transSelectorUnique hs hr hz.2 hw.2
  rfl

theorem transRecordUnique {z : TransWorld p} {t v : TransRecord p}
    (ht : transMatches z t) (hv : transMatches z v) : t = v := by
  have e := ht.1.symm.trans hv.1
  have hi := congrArg Prod.fst e
  have hj := congrArg Prod.snd e
  exact Subtype.ext (Prod.ext hi (Prod.ext hj
    (transRealizesUnique ht.2 hv.2)))

theorem transCard (hp : 5 ≤ p) :
    flatCount (p:=p) translationFlag = Nat.card (TransWorld p) := by
  choose L hL using transForward hp
  have b : Bijective L := by
    constructor
    · intro z w e
      exact transWorldUnique hp (hL z) (by rw [e]; exact hL w)
    · intro t
      obtain ⟨z,hz⟩ := transBackward hp t
      exact ⟨z,transRecordUnique (hL z) hz⟩
  exact Nat.card_congr (Equiv.ofBijective L b).symm

theorem transProductSum {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X → Y → Prop) (Q : X → Z → Prop) :
    (Nat.card {w : X × Y × Z // P w.1 w.2.1 ∧ Q w.1 w.2.2} : ℤ) =
      ∑ x, (Nat.card {z // Q x z} : ℤ) * Nat.card {y // P x y} := by
  rw [← frequencyI_card,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,mul_comm]
  simp only [frequencyI_and,← mul_sum,← sum_mul,frequencyI_card]

theorem transParameterSum (q : PlaneForm K) :
    (∑ a : V K × V K,
      (Nat.card {t // transGood (q,a) t} : ℤ) * Nat.card {g // transOK g (q,a)}) =
      (p:ℤ)^2 * ((∑ u, ∑ v, frequencyGoodCount (frequencyQ q.1 q.2.1 q.2.2 u v)) *
        planeB q.1 q.2.1 q.2.2) := by
  rw [Fintype.sum_prod_type,← Fintype.sum_prod_type
    (fun a : V K => frequencyGoodCount (frequencyQ q.1 q.2.1 q.2.2 a.1 a.2)),sum_mul,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change (∑ _ : V K, frequencyGoodCount (frequencyQ q.1 q.2.1 q.2.2 a.1 a.2) *
    planeB q.1 q.2.1 q.2.2) = _
  simp [sq,ZMod.card]

theorem flatTranslation_eq (hp : 5 ≤ p) :
    (flatCount (p:=p) translationFlag : ℤ) = translationTotal p := by
  rw [transCard hp]
  unfold TransWorld translationTotal
  rw [transProductSum (fun d g => transOK g d) transGood,
    Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun q _ => transParameterSum q

end
end GraphMatroidUltimate
