import GraphMatroidUltimateCore.ShearBasic

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}


theorem flatScale (hp : 5 ≤ p) (hi : flatStable f i) (hz : i.h = 0) (c : K) :
    ∃ k, flatStable f k ∧ k.h = 0 ∧ k.a = c • i.a ∧ k.b = c • i.b := by
  have h (n : ℕ) :
      ∃ k, flatStable f k ∧ k.h = 0 ∧ k.a = (n : K) • i.a ∧ k.b = (n : K) • i.b := by
    induction n with
    | zero =>
      exact ⟨cubeId K,flatStableId f,rfl,by simp [cubeId],by simp [cubeId]⟩
    | succ n ih =>
      obtain ⟨j,hj,hh,ha,hb⟩ := ih
      refine ⟨cubeJoin 0 i j,flatStableJoin hp hi hj,?_,?_,?_⟩ <;>
        simp [cubeJoin,hz,hh,loc,skew,ha,hb,add_smul,Prod.ext_iff]
  simpa using h c.val

theorem flatScaleH (hp : 5 ≤ p) (hi : flatStable f i) (c : K) :
    ∃ k, flatStable f k ∧ k.h = c * i.h := by
  have h (n : ℕ) : ∃ k, flatStable f k ∧ k.h = (n : K) * i.h := by
    induction n with
    | zero => exact ⟨cubeId K,flatStableId f,by simp [cubeId]⟩
    | succ n ih =>
      obtain ⟨j,hj,h⟩ := ih
      exact ⟨cubeJoin 0 j i,flatStableJoin hp hj hi,by simp [cubeJoin,h,add_mul]⟩
  simpa using h c.val

theorem flatHorizontal (hp : 5 ≤ p) (hi : flatStable f i)
    (hz : i.h = 0) (ha : i.a.2 = 0) (hne : i.a.1 ≠ 0) (c : K) :
    ∃ k, flatStable f k ∧ k.h = 0 ∧ k.a = (c,0) ∧ k.b = (c/i.a.1) • i.b := by
  obtain ⟨k,hk,hh,hx,hy⟩ := flatScale hp hi hz (c/i.a.1)
  exact ⟨k,hk,hh,by simp [hx,Prod.ext_iff,ha,div_mul_cancel₀ _ hne],hy⟩

theorem flatShearAny (hp : 5 ≤ p) (hi : flatStable f i) (hj : flatStable f j)
    (hz : i.h = 0) (ha : i.a.2 = 0) (hne : i.a.1 ≠ 0) (ho : j.h = 1) :
    ∃ i' j', shearFlag i' j' ∧ flatStable f i' ∧ flatStable f j' ∧
      j'.a.2 = j.a.2 ∧ (i.b.2 = 0 → j'.b.2 = j.b.2) := by
  obtain ⟨i',hi',hh,ha',_⟩ := flatHorizontal hp hi hz ha hne 1
  obtain ⟨k,hk,hhk,hak,hbk⟩ := flatHorizontal hp hi hz ha hne (-j.a.1)
  refine ⟨i',cubeJoin 0 k j,⟨hh,ha',?_,?_⟩,hi',flatStableJoin hp hk hj,?_,?_⟩
  · simp [cubeJoin,hhk,ho]
  · simp [cubeJoin,loc,skew,hhk,hak]
  · simp [cubeJoin,loc,skew,hak]
  · intro e
    simp [cubeJoin,loc,skew,hbk,e]

theorem flatShearNormalize (hp : 5 ≤ p) (hi : flatStable f i) (hj : flatStable f j)
    (hz : i.h = 0) (ha : i.a.2 = 0) (hb : i.b.2 = 0) (hne : i.a.1 ≠ 0) (ho : j.h = 1) :
    ∃ i' j', shearFlag i' j' ∧ flatStable f i' ∧ flatStable f j' ∧
      j'.a.2 = j.a.2 ∧ j'.b.2 = j.b.2 := by
  obtain ⟨i',j',h,hi',hj',e,d⟩ := flatShearAny hp hi hj hz ha hne ho
  exact ⟨i',j',h,hi',hj',e,d hb⟩

theorem flatShearUnique (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (h : shearFlag i j) (hi : flatStable f i) (hj : flatStable f j)
    {i' j' : CubeKey K} (h' : shearFlag i' j') (hi' : flatStable f i') (hj' : flatStable f j') :
    i = i' ∧ j = j' := by
  obtain rfl : i = i' := flatRowEq hp hf hi hi' (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
  obtain ⟨_,_,hd,he,hl,hb⟩ := shearStandard hp f hf i j h hi hj
  obtain ⟨_,_,_,_,hl',hb'⟩ := shearStandard hp f hf i j' h' hi hj'
  obtain ⟨k,hk,hkh,hka,hkb⟩ := flatScale hp hi h.1 (j.a.2-j'.a.2)
  have hc : cubeJoin 0 j' j = cubeJoin 0 k (cubeJoin 0 j j') := by
    apply flatRowEq hp hf (flatStableJoin hp hj' hj)
      (flatStableJoin hp hk (flatStableJoin hp hj hj'))
    · simp [cubeJoin,hkh,h.2.2.1,h'.2.2.1]
    · simp [cubeJoin,loc,skew,hkh,hka,h.2.1,h.2.2.1,h'.2.2.1,Prod.ext_iff]
      constructor <;> ring
  have hδ : j.b.2-j'.b.2 = (j.a.2-j'.a.2)*i.b.1 := by
    have h₁ := congrArg (fun t => t.b.1) hc
    simp [cubeJoin,loc,skew,hkh,hkb,h.2.2.1,h'.2.2.1] at h₁
    linear_combination h₁
  have hβ : j.a.2 = j'.a.2 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hd he)
    linear_combination hb - hb' - i.b.1*hl + i.b.1*hl' - (i.b.1-i.m)*hδ
  exact ⟨rfl,flatRowEq hp hf hj hj' (h.2.2.1.trans h'.2.2.1.symm)
    (Prod.ext (h.2.2.2.trans h'.2.2.2.symm) hβ)⟩

end
end GraphMatroidUltimate
