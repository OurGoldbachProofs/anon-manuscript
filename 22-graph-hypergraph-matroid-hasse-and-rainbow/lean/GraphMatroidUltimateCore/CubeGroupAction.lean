import GraphMatroidUltimateCore.CubeGroupKeys

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def cubeTurn (hp : 5 ≤ p) (v : K) (i : CubeKey K) (f : MapSet (factor 0 v)) :
    MapSet (factor 0 v) := by
  let r := Equiv.ofBijective (cubeRow v i) (cubeStepBij ..)
  let c := cubeCol v i
  refine ⟨fun x => c (f.val (r.symm x)),
    (cubeStepBij ..).injective.comp (f.property.1.comp r.symm.injective),?_⟩
  intro x y e
  obtain ⟨s,rfl⟩ := r.surjective x
  obtain ⟨t,rfl⟩ := r.surjective y
  simp only [r.symm_apply_apply] at e
  change op _ (cubeRow v i s) (cubeCol v i (f.val s)) =
    op _ (cubeRow v i t) (cubeCol v i (f.val t)) at e
  unfold cubeRow cubeCol at e
  rw [cubeProduct hp,cubeProduct hp] at e
  exact congrArg r (f.property.2 ((cubeStepBij ..).injective e))

theorem cubeTurnVal (hp : 5 ≤ p) (v : K) (i : CubeKey K) (f : MapSet (factor 0 v))
    (x : Point K) : (cubeTurn hp v i f).val (cubeRow v i x) = cubeCol v i (f.val x) := by
  let r := Equiv.ofBijective (cubeRow v i) (cubeStepBij ..)
  change cubeCol v i (f.val (r.symm (r x))) = _
  rw [r.symm_apply_apply]

theorem cubeTurnInjective (hp : 5 ≤ p) (v : K) (i : CubeKey K) :
    Injective (cubeTurn hp v i) := by
  intro f g e
  refine Subtype.ext (funext fun x => ?_)
  have h := cubeTurnVal hp v i f x
  rw [e,cubeTurnVal] at h
  exact (cubeStepBij ..).injective h.symm

theorem cubeTurnUnit (hp : 5 ≤ p) (v : K) (f : MapSet (factor 0 v)) :
    cubeTurn hp v (cubeId K) f = f := by
  refine Subtype.ext (funext fun x => ?_)
  simpa only [cubeRow,cubeCol,cubeId,Prod.fst_zero,Prod.snd_zero,zero_add,zero_mul,cubeStepZero]
    using cubeTurnVal hp v (cubeId K) f x

theorem cubeTurnJoin (hp : 5 ≤ p) (v : K) (i j : CubeKey K) (f : MapSet (factor 0 v)) :
    cubeTurn hp v (cubeJoin v i j) f = cubeTurn hp v i (cubeTurn hp v j f) := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨s,rfl⟩ := (show Bijective (cubeRow v (cubeJoin v i j)) from cubeStepBij ..).surjective x
  rw [cubeTurnVal,cubeRowJoin hp,cubeTurnVal,cubeTurnVal,cubeColJoin hp]

theorem cubeTurnPattern (hp : 5 ≤ p) (v : K) (i : CubeKey K) (f : MapSet (factor 0 v)) :
    rotate (i.h,i.a,i.b) (pattern (cubeTurn hp v i f)) = pattern f := by
  funext x y
  apply propext
  change (∃ t, ((cubeTurn hp v i f).val (loc i.h i.a x,t)).1 = loc i.h i.b y) ↔ _
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨⟨z,u⟩,e⟩ := (show Bijective (cubeRow v i) from cubeStepBij ..).surjective
      (loc i.h i.a x,t)
    obtain rfl : z = x := (loc_bij i.h i.a).injective (congrArg Prod.fst e)
    rw [← e,cubeTurnVal] at ht
    exact ⟨u,(loc_bij i.h i.b).injective ht⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(cubeRow v i (x,t)).2,congrArg Prod.fst (cubeTurnVal hp v i f (x,t))⟩

abbrev CubeMaps (v : K) := {f // CubeGood v f}

def cubeAct (hp : 5 ≤ p) (v : K) (i : CubeKey K) (f : CubeMaps v) : CubeMaps v :=
  ⟨cubeTurn hp v i f.val,by
    have e := transport (factor 0 v)
      (equivariantFactor v (by omega) (cubeFactorAssoc v)) (i.h,i.a,i.b)
      (pattern (cubeTurn hp v i f.val))
    rw [cubeTurnPattern] at e
    unfold CubeGood
    rw [← e]
    exact f.property⟩

theorem cubeActInj (hp : 5 ≤ p) (v : K) (i : CubeKey K) : Injective (cubeAct hp v i) :=
  fun _ _ e => Subtype.ext (cubeTurnInjective hp v i (congrArg Subtype.val e))

theorem cubeActJoin (hp : 5 ≤ p) (v : K) (i j : CubeKey K) (f : CubeMaps v) :
    cubeAct hp v (cubeJoin v i j) f = cubeAct hp v i (cubeAct hp v j f) :=
  Subtype.ext (cubeTurnJoin hp v i j f.val)

def cubeMoves (hp : 5 ≤ p) (v : K) : Moves (CubeKey K) (CubeMaps v) where
  act := cubeAct hp v
  unit f := ⟨cubeId K,Subtype.ext (cubeTurnUnit hp v f.val)⟩
  rebase i := ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (cubeJoinRight v i)),
    fun j => cubeActJoin hp v j i⟩

theorem cubeBlockDivides (hp : 5 ≤ p) (v : K) (f : CubeMaps v) :
    Nat.card ((cubeMoves hp v).block f) ∣ p^9 := by
  rw [← cubeKeyCard]
  apply (cubeMoves hp v).blockDvd _ (cubeActInj hp v)
  exact fun i => ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (cubeJoinLeft v i)),
    cubeActJoin hp v i⟩

end
end GraphMatroidUltimate
