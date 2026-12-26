import GraphMatroidUltimateCore.SingPairs
import GraphMatroidUltimateCore.FlatOrbits

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def otherFlag (b : Bool) (i j : CubeKey K) := if b then sumFlag i j else horizontalFlag i j

theorem switchHeights (hp : 5 ≤ p) (b : Bool) (f : FlatMap p)
    (hf : spreadPattern (pattern f)) (i j : CubeKey K) (hg : shearFlag i j)
    (hi : flatStable f i) (hj : flatStable f j) :
    ∃ k l, shearFlag k l ∧ flatStable (switchMap b f) k ∧ flatStable (switchMap b f) l ∧
      l.a.2 = (if b then j.a.2 + j.b.2 else -j.b.2) ∧
      l.b.2 = (if b then -j.b.2 else -j.a.2) := by
  obtain ⟨ht,_,hd,he,_⟩ := shearStandard hp f hf i j hg hi hj
  have hy : i.b.2=0 := congrArg (fun t => t.b.2) ht
  obtain ⟨hz,ha,ho,_⟩ := hg
  obtain ⟨k,l,hl,hk,hj',e,g⟩ := flatShearNormalize hp
    (switchStable hp b f i hi) (switchStable hp b f j hj)
    (by cases b <;> simp [switchKey,hz]) (by cases b <;> simp [switchKey,ha,hy])
    (by cases b <;> simp [switchKey,ha,hy]) (by cases b <;> simp [switchKey,ha,hd,he])
    (by cases b <;> simp [switchKey,ho])
  exact ⟨k,l,hl,hk,hj',by cases b <;> simp [e,switchKey],by cases b <;> simp [g,switchKey]⟩

theorem switchFrom (hp : 5 ≤ p) (b : Bool) (f : FlatMap p)
    (hf : spreadPattern (pattern f)) (hs : flatHasFlag f verticalFlag) :
    flatHasFlag (switchMap b f) (otherFlag b) := by
  obtain ⟨i,j,⟨h,a,c⟩,hi,hj⟩ := hs
  obtain ⟨k,l,hl,hk,hj',e,g⟩ := switchHeights hp b f hf i j h hi hj
  refine ⟨k,l,?_,hk,hj'⟩
  cases b
  · exact ⟨hl,by simp [g,a],by simp [e,c]⟩
  · exact ⟨hl,by simp [e,g,a],by simp [e,a,c]⟩

theorem switchBack (hp : 5 ≤ p) (b : Bool) (f : FlatMap p)
    (hf : spreadPattern (pattern f)) (hs : flatHasFlag f (otherFlag b)) :
    flatHasFlag (switchMap b f) verticalFlag := by
  obtain ⟨i,j,h,hi,hj⟩ := hs
  have hg : shearFlag i j := by cases b <;> exact h.1
  obtain ⟨k,l,hl,hk,hj',e,g⟩ := switchHeights hp b f hf i j hg hi hj
  refine ⟨k,l,⟨hl,?_,?_⟩,hk,hj'⟩
  · cases b
    · exact (e.trans (neg_eq_zero.mpr h.2.1))
    · exact e.trans h.2.1
  cases b
  · exact g ▸ neg_ne_zero.mpr h.2.2
  · have hv : j.b.2 ≠ 0 := by
      intro z
      exact h.2.2 (by simpa [z] using h.2.1)
    simpa [g] using hv

theorem switchedCounts (hp : 5 ≤ p) (b : Bool) :
    flatCount (p:=p) verticalFlag = flatCount (p:=p) (otherFlag b) := by
  have sub (i j : CubeKey K) (h : otherFlag b i j) : shearFlag i j := by
    cases b <;> exact h.1
  rw [flatFlagCount verticalFlag (fun _ _ _ _ _ h a i j c k l =>
        flatShearUnique hp h a.1 i j c.1 k l),
      flatFlagCount (otherFlag b) (fun _ _ _ _ _ h a i j c k l =>
        flatShearUnique hp h (sub _ _ a) i j (sub _ _ c) k l)]
  let E : FlatMap p ≃ FlatMap p :=
    ⟨switchMap b,switchMap b,switchTwice b,switchTwice b⟩
  apply sameSize E
  intro f
  constructor
  · exact fun h => ⟨switchSpread b h.1,switchFrom hp b f h.1 h.2⟩
  · intro h
    have t := switchSpread b h.1
    have g := switchBack hp b (E f) h.1 h.2
    change spreadPattern (pattern (switchMap b (switchMap b f))) at t
    change flatHasFlag (switchMap b (switchMap b f)) verticalFlag at g
    rw [switchTwice] at t g
    exact ⟨t,g⟩

end
end GraphMatroidUltimate
