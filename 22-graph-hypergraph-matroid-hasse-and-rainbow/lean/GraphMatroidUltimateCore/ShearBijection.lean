import GraphMatroidUltimateCore.ShearSpread

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

abbrev ShearMaps (a : ShearData p) :=
  {f : FlatMap p // flatStable f (shearFirst a) ∧ flatStable f (shearSecond a) ∧
    spreadPattern (pattern f)}

abbrev ShearChoices (a : ShearData p) :=
  {t : FrequencyPair p × (K → V K) //
    (∀ i, shearWeight a (t.2 i) = frequencyWord t.1 i) ∧ shearVaried t.2}

def shearPerm (π : K → K) (h : Injective π) : Equiv.Perm K :=
  Equiv.ofBijective π ⟨h,Finite.surjective_of_injective h⟩

def shearDecode (hp : 5 ≤ p) (a : ShearData p) (x : ShearMaps a) : ShearChoices a := by
  have h := shearRead_law hp a x.val x.property.1 x.property.2.1
  let π := shearPerm _ ((shearColumn_inj h).mp x.val.property.1)
  let σ := shearPerm _ ((shearSymbol_inj hp h).mp x.val.property.2)
  refine ⟨((π,σ),shearRead x.val.val),?_,(shearSpread hp x.val h).mp x.property.2.2⟩
  intro i
  change shearWeight a (shearRead x.val.val i) =
    shearThird a (shearRead x.val.val) (shearLabel a x.val.val) i - shearLabel a x.val.val i - i
  rw [shearThird]
  abel

theorem shearDecode_law (hp : 5 ≤ p) (a : ShearData p) (x : ShearMaps a) :
    shearLaw a x.val.val (shearDecode hp a x).val.2 (shearDecode hp a x).val.1.1 :=
  shearRead_law hp a x.val x.property.1 x.property.2.1

theorem shearChoices_third (a : ShearData p) (t : ShearChoices a) :
    shearThird a t.val.2 t.val.1.1 = t.val.1.2 := by
  funext i
  rw [shearThird,t.property.1 i,frequencyWord]
  abel

def shearEncode (hp : 5 ≤ p) (a : ShearData p) (t : ShearChoices a) : ShearMaps a := by
  have h := shearRealize_law a t.val.2 t.val.1.1
  have he : Injective (shearThird a t.val.2 t.val.1.1) := by
    rw [shearChoices_third]
    exact t.val.1.2.injective
  let f : FlatMap p := ⟨_,(shearColumn_inj h).mpr t.val.1.1.injective,
    (shearSymbol_inj hp h).mpr he⟩
  have hf := shearLaw_fixed hp f h
  exact ⟨f,hf.1,hf.2,(shearSpread hp f h).mpr t.property.2⟩

theorem shearEncode_law (hp : 5 ≤ p) (a : ShearData p) (t : ShearChoices a) :
    shearLaw a (shearEncode hp a t).val.val t.val.2 t.val.1.1 :=
  shearRealize_law a t.val.2 t.val.1.1

theorem shearChoices_unique (a : ShearData p) (x y : ShearChoices a) (f : Point K → Point K)
    (h : shearLaw a f x.val.2 x.val.1.1) (g : shearLaw a f y.val.2 y.val.1.1) : x = y := by
  have hy := (shearLaw_values h).1.symm.trans (shearLaw_values g).1
  have hπ := (shearLaw_values h).2.symm.trans (shearLaw_values g).2
  refine Subtype.ext (Prod.ext (Prod.ext (Equiv.ext (congrFun hπ)) ?_) hy)
  apply Equiv.ext
  intro i
  have he : (x.val.1.2 : K → K) = y.val.1.2 := by
    rw [← shearChoices_third,← shearChoices_third,hy,hπ]
  exact congrFun he i

def shearEquiv (hp : 5 ≤ p) (a : ShearData p) : ShearMaps a ≃ ShearChoices a where
  toFun := shearDecode hp a
  invFun := shearEncode hp a
  left_inv x := Subtype.ext (Subtype.ext (shearLaw_unique
    (shearEncode_law hp a (shearDecode hp a x)) (shearDecode_law hp a x)))
  right_inv t := shearChoices_unique a _ _ _
    (shearDecode_law hp a (shearEncode hp a t)) (shearEncode_law hp a t)

end
end GraphMatroidUltimate
