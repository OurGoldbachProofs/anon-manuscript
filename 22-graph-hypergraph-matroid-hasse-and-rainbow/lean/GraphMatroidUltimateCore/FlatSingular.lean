import GraphMatroidUltimateCore.FlatOrbits
import GraphMatroidUltimateCore.SingCount

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}


theorem flatNonzeroHeights (hp : 5 ≤ p) (hf : spreadPattern (pattern f))
    (h : shearFlag i j) (hi : flatStable f i) (hj : flatStable f j)
    (ha : j.a.2 = 0) (hb : j.b.2 = 0) : False := by
  obtain ⟨eq,_,_,_,_,_⟩ := shearStandard hp f hf i j h hi hj
  have ht : i.b.2 = 0 := congrArg (fun k => k.b.2) eq
  obtain ⟨x,y,z,hy,hz,hn⟩ := (hf (0,1) (by simp)).1
  simp [dot] at hn
  obtain ⟨k,hk,h₀,h₁,h₂⟩ := flatScale hp hi h.1 (-x.2)
  let t := cubeJoin 0 k j
  have th : t.h = 1 := by simp [t,cubeJoin,h₀,h.2.2.1]
  have tx : loc t.h t.a x = x := by
    simp [t,cubeJoin,loc,skew,h₀,h₁,h.2.1,h.2.2.1,h.2.2.2,ha]
  have tb : t.b.2 = 0 := by simp [t,cubeJoin,loc,skew,h₂,ht,hb]
  have hs (u : V K) (hu : pattern f x u) : pattern f x (loc t.h t.b u) := by
    have e : pattern f (loc t.h t.a x) (loc t.h t.b u) :=
      flatStep hp (flatStableJoin hp hk hj) hu
    rwa [tx] at e
  have h0 := (cubePeriod (k:=factor 0 0) ⟨f,rfl⟩ x y z hy hz hn t.h t.b tb hs).1
  exact one_ne_zero (th.symm.trans h0)

def flatEvent (P : CubeKey K → CubeKey K → Prop) (t : FlatRecord p) :=
  P t.1 t.2.1 ∧ flatStable t.2.2 t.1 ∧ flatStable t.2.2 t.2.1 ∧ spreadPattern (pattern t.2.2)

theorem flatSingular (hp : 5 ≤ p) :
    flatCount (p:=p) shearFlag =
      flatCount (p:=p) regularFlag + flatCount (p:=p) verticalFlag +
        flatCount (p:=p) horizontalFlag + flatCount (p:=p) sumFlag := by
  let P := flatEvent (p:=p) shearFlag
  let A (r : FlatRecord p) := r.2.1.a.2 = 0
  let B (r : FlatRecord p) := r.2.1.b.2 = 0
  let C (r : FlatRecord p) := r.2.1.a.2+r.2.1.b.2 = 0
  let Q := fun r => P r ∧ ¬A r
  let U := fun r => Q r ∧ ¬B r
  have v : (fun r => P r ∧ A r) = flatEvent verticalFlag := by
    funext r
    apply propext
    constructor
    · rintro ⟨⟨h,hi,hj,hf⟩,a⟩
      exact ⟨⟨h,a,flatNonzeroHeights hp hf h hi hj a⟩,hi,hj,hf⟩
    · exact fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩
  have u : (fun r => Q r ∧ B r) = flatEvent horizontalFlag := by
    funext r
    exact propext ⟨fun h => ⟨⟨h.1.1.1,h.2,h.1.2⟩,h.1.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1,h.2⟩,h.1.2.2⟩,h.1.2.1⟩⟩
  have s : (fun r => U r ∧ C r) = flatEvent sumFlag := by
    funext r
    apply propext
    constructor
    · exact fun h => ⟨⟨h.1.1.1.1,h.2,h.1.1.2⟩,h.1.1.1.2⟩
    · rintro ⟨⟨h,c,a⟩,t⟩
      refine ⟨⟨⟨⟨h,t⟩,a⟩,?_⟩,c⟩
      intro b
      exact a (by simpa [show r.2.1.b.2 = 0 from b] using c)
  have r : (fun r => U r ∧ ¬C r) = flatEvent regularFlag := by
    funext r
    exact propext ⟨fun h => ⟨⟨h.1.1.1.1,h.1.1.2,h.1.2,h.2⟩,h.1.1.1.2⟩,fun h =>
      ⟨⟨⟨⟨h.1.1,h.2⟩,h.1.2.1⟩,h.1.2.2.1⟩,h.1.2.2.2⟩⟩
  change Nat.card (Subtype P) = _
  rw [flatSplit P A,flatSplit Q B,flatSplit U C,v,u,s,r]
  change _ = Nat.card (Subtype (flatEvent (p:=p) regularFlag)) +
    Nat.card (Subtype (flatEvent (p:=p) verticalFlag)) +
    Nat.card (Subtype (flatEvent (p:=p) horizontalFlag)) +
    Nat.card (Subtype (flatEvent (p:=p) sumFlag))
  ac_rfl

end
end GraphMatroidUltimate
