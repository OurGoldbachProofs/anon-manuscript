import GraphMatroidUltimateCore.CubeBridge

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
variable {f : FlatMap p} {i j : CubeKey (ZMod p)}

theorem flatStableTurn (hp : 5 ≤ p) :
    flatStable f i ↔ cubeTurn hp 0 i f = f := by
  constructor
  · intro hi
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨y,rfl⟩ := (show Bijective (cubeRow 0 i) from cubeStepBij ..).surjective x
    rw [cubeTurnVal,hi]
  · intro e x
    have h := cubeTurnVal hp 0 i f x
    rwa [e] at h

theorem flatStableJoin (hp : 5 ≤ p) (hi : flatStable f i) (hj : flatStable f j) :
    flatStable f (cubeJoin 0 i j) := by
  intro t
  rw [cubeRowJoin hp,hi,hj,cubeColJoin hp]

theorem flatStableId (f : FlatMap p) : flatStable f (cubeId K) := by
  intro t
  simp only [cubeRow,cubeCol,cubeId,Prod.fst_zero,Prod.snd_zero,zero_add,zero_mul,cubeStepZero]

theorem flatJoinId (i : CubeKey K) : cubeJoin 0 i (cubeId K) = i := by
  simp [cubeJoin,cubeId,cubeOff,loc,skew]
  simp only [show ((0,0) : V K) = 0 by rfl,zero_add]

theorem flatIdJoin (i : CubeKey K) : cubeJoin 0 (cubeId K) i = i := by
  simp [cubeJoin,cubeId,cubeOff,loc,skew]

theorem flatAssoc (hp : 5 ≤ p) (i j k : CubeKey K) :
    cubeJoin 0 (cubeJoin 0 i j) k = cubeJoin 0 i (cubeJoin 0 j k) := by
  have hn := twoUnit (p:=p) (by omega)
  simp [cubeJoin,cubeOff,loc,skew,Prod.ext_iff]
  split_ands <;> (try field_simp) <;> ring

def flatInv (i : CubeKey K) : CubeKey K :=
  Classical.choose (Finite.surjective_of_injective (cubeJoinRight 0 i) (cubeId K))

theorem flatInvJoin (i : CubeKey K) : cubeJoin 0 (flatInv i) i = cubeId K :=
  Classical.choose_spec (Finite.surjective_of_injective (cubeJoinRight 0 i) (cubeId K))

theorem flatJoinInv (hp : 5 ≤ p) (i : CubeKey K) : cubeJoin 0 i (flatInv i) = cubeId K := by
  apply cubeJoinLeft 0 (flatInv i)
  rw [← flatAssoc hp,flatInvJoin,flatIdJoin,flatJoinId]

theorem flatStableInv (hp : 5 ≤ p) (hi : flatStable f i) : flatStable f (flatInv i) := by
  rw [flatStableTurn hp] at hi ⊢
  rw [← hi, ← cubeTurnJoin,flatInvJoin,cubeTurnUnit,hi]

theorem flatStep (hp : 5 ≤ p) (hi : flatStable f i) {x y : V K} (h : pattern f x y) :
    pattern f (loc i.h i.a x) (loc i.h i.b y) := by
  have he := cubeTurnPattern hp 0 i f
  rw [(flatStableTurn hp).mp hi] at he
  exact (congrFun (congrFun he x) y).mpr h

end
end GraphMatroidUltimate
