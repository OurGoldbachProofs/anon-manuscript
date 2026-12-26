import GraphMatroidUltimateCore.CubeBridge

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def regularFlag (i j : CubeKey K) : Prop :=
  shearFlag i j ∧ j.a.2 ≠ 0 ∧ j.b.2 ≠ 0 ∧ j.a.2 + j.b.2 ≠ 0

def shearT (d m u w : K) : CubeKey K :=
  ⟨0,0,m,u,w,(1,0),(d,0)⟩

def shearL (β γ δ r s u w : K) : CubeKey K :=
  ⟨1,r,s,u,w,(0,β),(γ,δ)⟩

theorem shearRowComm (i j : CubeKey K) (hg : shearFlag i j) :
    (cubeJoin 0 i j).a = (cubeJoin 0 j i).a := by
  obtain ⟨hi,ha,hj,_⟩ := hg
  simp [cubeJoin,loc,skew,hi,ha,hj]
  ring

theorem shearConditions (i j : CubeKey K) (hg : shearFlag i j)
    (hc : cubeJoin 0 i j = cubeJoin 0 j i) :
    i = shearT i.b.1 i.m i.u i.w ∧
    j = shearL j.a.2 j.b.1 j.b.2 j.l j.m j.u j.w ∧
    j.l = (1+i.m)*j.a.2 ∧ i.b.1*(j.l+j.b.2) = i.m*j.b.2 := by
  obtain ⟨hi,ha,hj,hx⟩ := hg
  have hm := congrArg CubeKey.m hc
  have hb := congrArg (fun k => k.b.1) hc
  have hu := congrArg CubeKey.u hc
  have hw := congrArg CubeKey.w hc
  simp only [cubeJoin,loc,skew,hi,hj,Prod.fst_add] at hm hb
  have hl : i.l = 0 := by linear_combination hm
  have hz : i.b.2 = 0 := by linear_combination -hb
  refine ⟨?_,?_,?_,?_⟩
  · exact (cubeTuple K).injective (by
      change (i.h,i.l,i.m,i.u,i.w,i.a,i.b) = (0,0,i.m,i.u,i.w,(1,0),(i.b.1,0))
      rw [hi,hl,ha,← hz])
  · exact (cubeTuple K).injective (by
      change (j.h,j.l,j.m,j.u,j.w,j.a,j.b) = (1,j.l,j.m,j.u,j.w,(0,j.a.2),(j.b.1,j.b.2))
      rw [hj,← hx])
  · simp [cubeJoin,cubeOff,ha,hi,hj,hl] at hu
    linear_combination -hu
  · simp [cubeJoin,cubeOff,hi,hj,hl,hz] at hw
    linear_combination -hw

end
end GraphMatroidUltimate
