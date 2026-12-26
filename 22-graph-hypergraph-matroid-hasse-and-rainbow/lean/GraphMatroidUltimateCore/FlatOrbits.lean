import GraphMatroidUltimateCore.FlatMass

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}


theorem flatSplit {X : Type} [Finite X] (P Q : X → Prop) :
    Nat.card {x // P x} = Nat.card {x // P x ∧ Q x} + Nat.card {x // P x ∧ ¬Q x} := by
  have e (R : X → Prop) : Nat.card {x : Subtype P // R x.val} = Nat.card {x // P x ∧ R x} :=
    Nat.card_congr ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,
      fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Set.ncard_add_ncard_compl {x : Subtype P | Q x.val},← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq,← e Q,← e (fun x => ¬Q x)]
  rfl

theorem flatFlagCount (P : CubeKey K → CubeKey K → Prop)
    (uniq : ∀ (f : FlatMap p) i j i' j', spreadPattern (pattern f) →
      P i j → flatStable f i → flatStable f j →
      P i' j' → flatStable f i' → flatStable f j' → i = i' ∧ j = j') :
    flatCount P = Nat.card {f : FlatMap p // spreadPattern (pattern f) ∧ flatHasFlag f P} := by
  let X := {t : FlatRecord p // P t.1 t.2.1 ∧ flatStable t.2.2 t.1 ∧
    flatStable t.2.2 t.2.1 ∧ spreadPattern (pattern t.2.2)}
  let Y := {f : FlatMap p // spreadPattern (pattern f) ∧ flatHasFlag f P}
  let g : X → Y := fun t =>
    ⟨t.val.2.2,t.property.2.2.2,t.val.1,t.val.2.1,
      t.property.1,t.property.2.1,t.property.2.2.1⟩
  apply Nat.card_congr
  apply Equiv.ofBijective g
  constructor
  · rintro ⟨⟨i,j,f⟩,h,hi,hj,hf⟩ ⟨⟨i',j',f'⟩,h',hi',hj',_⟩ e
    obtain rfl : f = f' := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := uniq f i j i' j' hf h hi hj h' hi' hj'
    rfl
  · rintro ⟨f,hf,i,j,h,hi,hj⟩
    exact ⟨⟨(i,j,f),h,hi,hj,hf⟩,rfl⟩

theorem flatPartition (hp : 5 ≤ p) :
    flatGoodCount p = flatCount (p:=p) translationFlag +
      (flatCount (p:=p) shearFlag + Nat.card {f : FlatMap p // flatSparse f}) := by
  let G (f : FlatMap p) := spreadPattern (pattern f)
  let T (f : FlatMap p) := flatHasFlag f translationFlag
  let S (f : FlatMap p) := flatHasFlag f shearFlag
  have es : (fun f => (G f ∧ ¬T f) ∧ S f) = (fun f => G f ∧ S f) := by
    funext f
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun t => flatFlagDisjoint hp h.1 t h.2⟩,h.2⟩⟩
  have ep : (fun f => (G f ∧ ¬T f) ∧ ¬S f) = flatSparse := by
    funext f
    exact propext ⟨fun h => ⟨h.1.1,flatSmall hp h.1.1 h.1.2 h.2⟩,fun h =>
      ⟨⟨h.1,(flatNoFlags hp h.2).1⟩,(flatNoFlags hp h.2).2⟩⟩
  unfold flatGoodCount
  rw [flatSplit G T,flatSplit (fun f => G f ∧ ¬T f) S,es,ep]
  rw [flatFlagCount (p:=p) translationFlag,flatFlagCount (p:=p) shearFlag]
  · exact fun _ _ _ _ _ hf h hi hj h' hi' hj' => flatShearUnique hp hf h hi hj h' hi' hj'
  · intro f i j k l hf h hi hj h' hk hl
    exact ⟨flatRowEq hp hf hi hk (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm),
      flatRowEq hp hf hj hl (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm)⟩

theorem flatOrbits (hp : 5 ≤ p) :
    (p:ℤ)^8 ∣ (flatGoodCount p : ℤ) - flatCount (p:=p) translationFlag -
      flatCount (p:=p) shearFlag := by
  rw [flatPartition hp]
  push_cast
  rw [add_sub_cancel_left,add_sub_cancel_left]
  exact_mod_cast flatSparseCount hp

end
end GraphMatroidUltimate
