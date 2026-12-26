import GraphMatroidUltimateCore.FlatFlags

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}


def flatHasFlag (f : FlatMap p) (P : CubeKey K → CubeKey K → Prop) : Prop :=
  ∃ i j, P i j ∧ flatStable f i ∧ flatStable f j

abbrev FlatStab (f : FlatMap p) := {i // flatStable f i}

theorem flatFlagDisjoint (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (ht : flatHasFlag f translationFlag) (hs : flatHasFlag f shearFlag) : False := by
  obtain ⟨_,k,⟨_,_,hk₀,hk₁⟩,_,hk⟩ := ht
  obtain ⟨i,j,h,hi,hj⟩ := hs
  have h' : shearFlag i (cubeJoin 0 k j) :=
    ⟨h.1,h.2.1,by simp [cubeJoin,hk₀,h.2.2.1],
     by simp [cubeJoin,loc,skew,hk₀,hk₁,h.2.2.2]⟩
  have he := (flatShearUnique hp hf h hi hj h' hi (flatStableJoin hp hk hj)).2
  have e := congrArg (fun q => q.a.2) he
  simp [cubeJoin,loc,skew,hk₁] at e

theorem flatTranslationPair (hp : 5 ≤ p) (hi : flatStable f i) (hj : flatStable f j)
    (hi₀ : i.h = 0) (hi₁ : i.a = (1,0)) (hj₀ : j.h = 0) (hj₁ : j.a.2 ≠ 0) :
    flatHasFlag f translationFlag := by
  obtain ⟨k,hk,h₀,ha,_⟩ := flatScale hp hj hj₀ j.a.2⁻¹
  obtain ⟨u,hu,u₀,ua,_⟩ := flatScale hp hi hi₀ (-k.a.1)
  refine ⟨i,cubeJoin 0 u k,⟨hi₀,hi₁,by simp [cubeJoin,u₀,h₀],?_⟩,hi,flatStableJoin hp hu hk⟩
  simp [cubeJoin,loc,skew,ua,u₀,hi₁,ha,inv_mul_cancel₀ hj₁]

theorem flatSmallOfHorizontal (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (ht : ¬flatHasFlag f translationFlag) (hs : ¬flatHasFlag f shearFlag)
    (hi : flatStable f i) (hi₀ : i.h = 0) (hi₁ : i.a = (1,0)) :
    Nat.card (FlatStab f) ≤ p := by
  have h (k : FlatStab f) : k.val.h = 0 ∧ k.val.a.2 = 0 := by
    have hk : k.val.h = 0 := by
      by_contra hn
      obtain ⟨u,hu,ho⟩ := flatScaleH hp k.property k.val.h⁻¹
      rw [inv_mul_cancel₀ hn] at ho
      obtain ⟨r,s,h,hr,hs',_⟩ := flatShearAny hp hi hu hi₀ (by rw [hi₁])
        (by simp [hi₁]) ho
      exact hs ⟨r,s,h,hr,hs'⟩
    exact ⟨hk,Classical.byContradiction fun hn => ht (flatTranslationPair hp hi k.property hi₀ hi₁ hk hn)⟩
  have inj : Injective (fun k : FlatStab f => k.val.a.1) := by
    intro r s he
    exact Subtype.ext (flatRowEq hp hf r.property s.property ((h r).1.trans (h s).1.symm)
      (Prod.ext he ((h r).2.trans (h s).2.symm)))
  simpa using Nat.card_le_card_of_injective _ inj

theorem flatHeightEq (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (hh : ¬∃ t, flatStable f t ∧ t.h = 0 ∧ t.a = (1,0))
    (hi : flatStable f i) (hj : flatStable f j) (he : i.h = j.h) (ea : i.a.2 = j.a.2) :
    i = j := by
  let k := cubeJoin 0 (flatInv j) i
  have hk := flatStableJoin hp (flatStableInv hp hj) hi
  have hk₀ : k.h = 0 := by
    simpa only [k,cubeJoin,cubeId,he] using congrArg CubeKey.h (flatInvJoin j)
  have hk₂ : k.a.2 = 0 := by
    simpa [k,cubeJoin,cubeId,loc,skew,ea] using congrArg (fun q => q.a.2) (flatInvJoin j)
  have hk₁ : k.a.1 = 0 := by
    by_contra hn
    obtain ⟨r,hr,h₀,h₁,_⟩ := flatHorizontal hp hk hk₀ hk₂ hn 1
    exact hh ⟨r,hr,h₀,h₁⟩
  apply cubeJoinLeft 0 (flatInv j)
  rw [flatInvJoin]
  exact flatNoRow hp f hf k hk hk₀ (Prod.ext hk₁ hk₂)

theorem flatSmall (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (ht : ¬flatHasFlag f translationFlag) (hs : ¬flatHasFlag f shearFlag) :
    Nat.card (FlatStab f) ≤ p := by
  by_cases hh : ∃ t, flatStable f t ∧ t.h = 0 ∧ t.a = (1,0)
  · obtain ⟨t,h,h₀,h₁⟩ := hh
    exact flatSmallOfHorizontal hp hf ht hs h h₀ h₁
  by_cases h : ∀ t : FlatStab f, t.val.h = 0
  · have inj : Injective (fun t : FlatStab f => t.val.a.2) := by
      intro r s he
      exact Subtype.ext (flatHeightEq hp hf hh r.property s.property ((h r).trans (h s).symm) he)
    simpa using Nat.card_le_card_of_injective _ inj
  obtain ⟨t,ht⟩ := not_forall.mp h
  have prop (k : FlatStab f) : t.val.h * k.val.a.2 = k.val.h * t.val.a.2 := by
    have e := flatHeightEq hp hf hh (flatStableJoin hp t.property k.property)
      (flatStableJoin hp k.property t.property) (add_comm _ _) (add_comm _ _)
    have a := congrArg (fun q => q.a.1) e
    simp only [cubeJoin,loc,skew,Prod.fst_add] at a
    linear_combination a
  have inj : Injective (fun k : FlatStab f => k.val.h) := by
    intro r s he
    refine Subtype.ext (flatHeightEq hp hf hh r.property s.property he ?_)
    apply mul_left_cancel₀ ht
    change r.val.h = s.val.h at he
    rw [prop,prop,he]
  simpa using Nat.card_le_card_of_injective _ inj


theorem flatLarge (hp : 5 ≤ p) (hi : flatStable f i) (hi₀ : i.h = 0) (hi₁ : i.a = (1,0))
    (q : CubeKey K → K) (hq : ∀ k t, k.h = 0 → k.a.2 = 0 → q (cubeJoin 0 k t) = q t)
    (h : ∀ y, ∃ t, flatStable f t ∧ q t = y) : p < Nat.card (FlatStab f) := by
  choose u hu uh ua ub using fun x => flatHorizontal hp hi hi₀ (by rw [hi₁]) (by simp [hi₁]) x
  choose v hv hqv using h
  let g : K × K → FlatStab f := fun a =>
    ⟨cubeJoin 0 (u a.1) (v a.2),flatStableJoin hp (hu a.1) (hv a.2)⟩
  have inj : Injective g := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have e : cubeJoin 0 (u x) (v y) = cubeJoin 0 (u x') (v y') := congrArg Subtype.val he
    have d := congrArg q e
    rw [hq _ _ (uh x) (by rw [ua]),hq _ _ (uh x') (by rw [ua]),hqv,hqv] at d
    subst y'
    have c := congrArg CubeKey.a (cubeJoinRight 0 (v y) e)
    rw [ua,ua] at c
    have e₁ : x = x' := congrArg Prod.fst c
    rw [e₁]
  have b := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod,Nat.card_zmod] at b
  exact lt_of_lt_of_le (by nlinarith) b

theorem flatNoFlags (hp : 5 ≤ p) (h : Nat.card (FlatStab f) ≤ p) :
    ¬flatHasFlag f translationFlag ∧ ¬flatHasFlag f shearFlag := by
  constructor
  · rintro ⟨i,j,⟨hi₀,hi₁,hj₀,hj₁⟩,hi,hj⟩
    apply not_lt_of_ge h
    apply flatLarge hp hi hi₀ hi₁ (fun k => k.a.2)
    · intro k t _ e
      simp [cubeJoin,loc,skew,e]
    · intro y
      obtain ⟨k,hk,_,ha,_⟩ := flatScale hp hj hj₀ y
      exact ⟨k,hk,by simp [ha,hj₁]⟩
  · rintro ⟨i,j,⟨hi₀,hi₁,hj₀,_⟩,hi,hj⟩
    apply not_lt_of_ge h
    apply flatLarge hp hi hi₀ hi₁ CubeKey.h
    · intro k t e _
      simp [cubeJoin,e]
    · intro y
      obtain ⟨k,hk,ha⟩ := flatScaleH hp hj y
      exact ⟨k,hk,by simp [ha,hj₀]⟩

end
end GraphMatroidUltimate
