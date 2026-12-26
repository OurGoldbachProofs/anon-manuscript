import GraphMatroidUltimateCore.CubeGroupAction
import Mathlib.Data.Set.Card

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def cubeImage (i : CubeKey K) (x : V K) := (loc i.h i.a x).1

theorem cubeImageEq (v : K) (i j k : CubeKey K) (x : V K) (e : cubeImage i x = cubeImage j x)
    (unit : cubeJoin v k i = cubeId K) (height : (cubeJoin v k j).a.2 = 0) :
    cubeImage (cubeJoin v k j) x = x.1 := by
  have z := congrArg (fun q : CubeKey K => q.a.2) unit
  simp only [cubeJoin,loc,skew,Prod.snd_add,cubeId,Prod.snd_zero] at z height
  have he : loc i.h i.a x = loc j.h j.a x := by
    refine Prod.ext e ?_
    change x.2+i.a.2 = x.2+j.a.2
    rw [add_right_cancel (z.trans height.symm)]
  have h : cubeImage (cubeJoin v k j) x = cubeImage (cubeJoin v k i) x := by
    simp only [cubeImage,cubeJoin,loc_join,he]
  rw [h,unit]
  simp [cubeImage,cubeId,loc_zero]

theorem cubeBlockSize (hp : 5 ≤ p) (v : K) (f : CubeMaps v) (x : V K)
    (fix : ∀ i : CubeKey K, cubeAct hp v i f = f →
      i.a.2 = 0 ∧ (cubeImage i x = x.1 → i = cubeId K)) :
    p^8 ∣ Nat.card ((cubeMoves hp v).block f) := by
  let U := (cubeMoves hp v).block f
  let g (i : CubeKey K) : U × K := (⟨cubeAct hp v i f,i,rfl⟩,cubeImage i x)
  have inj : Injective g := by
    intro i j h
    have act : cubeAct hp v i f = cubeAct hp v j f := congrArg (fun z => z.1.val) h
    have im : cubeImage i x = cubeImage j x := congrArg Prod.snd h
    obtain ⟨k,hk⟩ := Finite.surjective_of_injective (cubeJoinRight v i) (cubeId K)
    change cubeJoin v k i = cubeId K at hk
    have eq : cubeAct hp v (cubeJoin v k j) f = f := by
      rw [cubeActJoin,← act,← cubeActJoin,hk]
      exact Subtype.ext (cubeTurnUnit hp v f.val)
    obtain ⟨zero,back⟩ := fix _ eq
    exact cubeJoinLeft v k (hk.trans (back (cubeImageEq v i j k x im hk zero)).symm)
  have b := Nat.card_le_card_of_injective g inj
  rw [cubeKeyCard,Nat.card_prod,Nat.card_zmod] at b
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (cubeBlockDivides hp v f)
  change p^9 ≤ Nat.card ((cubeMoves hp v).block f) * p at b
  rw [e,← pow_succ] at b
  have le := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp b
  rw [e]
  exact pow_dvd_pow p (by omega)

theorem cubeOtherLayers (v : K) :
    p^8 ∣ Nat.card {f // ¬CubeGood v f} := by
  classical
  let X := {f // ¬CubeGood v f}
  apply dvdFibers (fun f : X => pattern f.val)
  intro s
  by_cases h : p^8 ∣ Nat.card (Fiber (factor 0 v) s)
  · let e : {f : X // pattern f.val = s} ≃ Fiber (factor 0 v) s :=
      ⟨fun f => ⟨f.val.val,f.property⟩, fun f => ⟨⟨f.val,fun h' =>
        h' (by rw [f.property]; exact h)⟩,f.property⟩,
       fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e]
    exact h
  · have : IsEmpty {f : X // pattern f.val = s} := ⟨fun f =>
      f.val.property (by unfold CubeGood; rw [f.property]; exact h)⟩
    simp

theorem cubeOrbits (hp : 5 ≤ p) (v : K)
    (fix : ∀ f : MapSet (factor 0 v), CubeGood v f → ∃ x : V K,
      ∀ (h l m u w : K) (a b : V K),
      (∀ t, f.val (cubeStep v h l (m+a.1) u a t) =
        cubeStep v h (l+b.2) (m+b.2*h) w b (f.val t)) →
        a.2=0 ∧ ((loc h a x).1=x.1 → h=0 ∧ l=0 ∧ m=0 ∧ u=0 ∧ w=0 ∧ a=0 ∧ b=0)) :
    p^8 ∣ Nat.card (MapSet (factor 0 v)) := by
  have good : p^8 ∣ Nat.card (CubeMaps v) := by
    apply (cubeMoves hp v).byBlocks id
    · simp
    intro f
    apply dvd_mul_of_dvd_left
    obtain ⟨x,hx⟩ := fix _ f.property
    apply cubeBlockSize hp v f x
    rintro ⟨h,l,m,u,w,a,b⟩ e
    obtain ⟨z,back⟩ := hx h l m u w a b (by
      intro t
      have he := cubeTurnVal hp v ⟨h,l,m,u,w,a,b⟩ f.val t
      change (cubeAct hp v ⟨h,l,m,u,w,a,b⟩ f).val.val _ = _ at he
      rw [e] at he
      exact he)
    refine ⟨z,fun he => ?_⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := back he
    rfl
  rw [← Set.ncard_add_ncard_compl {f | CubeGood v f},← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq]
  exact dvd_add good (cubeOtherLayers v)

end
end GraphMatroidUltimate
