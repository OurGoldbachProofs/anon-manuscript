import GraphMatroidUltimateCore.SingMixed

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

namespace Vertical

def coords (F : Type) : Vertical F ≃ F × F × F × F × F × F × F × F :=
  ⟨fun D => (D.d,D.u,D.w,D.g,D.b,D.s,D.U,D.W),
   fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance {F : Type} [Finite F] : Finite (Vertical F) := Finite.of_equiv _ (coords F).symm

variable (D : Vertical (ZMod p))

def shift (a : K × K × K) : Vertical K :=
  let l := a.1
  let m := a.2.1
  let z := a.2.2
  ⟨D.d,D.u+l,D.w+l*D.d,D.g-z,D.b,D.s+l,D.U,
     D.W+(l+z)*D.g+m*D.b-z^2/2-(D.s+l+D.b)*z⟩

def key (a : K × K × K) : CubeKey K := ⟨0,a.1,a.2.1,0,0,0,(0,a.2.2)⟩

theorem shiftZero : D.shift 0 = D := by simp [shift]

theorem shiftAdd (hp : 5 ≤ p) (a b : K × K × K) :
    D.shift (a+b) = (D.shift a).shift b := by
  have hn := twoUnit (p:=p) (by omega)
  simp [shift]
  split_ands <;> (try field_simp) <;> ring

theorem shiftInj (h : D.Valid) : Injective D.shift := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e
  obtain rfl : a=x := add_left_cancel (congrArg Vertical.u e)
  obtain rfl : c=z := sub_right_inj.mp (congrArg Vertical.g e)
  have e' := congrArg Vertical.W e
  have : b=y := by simpa [shift,h.2.2] using e'
  rw [this]

theorem shiftSmall (a : K × K × K) :
    cubeJoin 0 (D.shift a).small (key a) = cubeJoin 0 (key a) D.small := by
  simp [cubeJoin,small,shift,key,cubeOff,loc,skew]
  split_ands <;> ring

theorem shiftLarge (hp : 5 ≤ p) (a : K × K × K) :
    cubeJoin 0 (D.shift a).large (key a) = cubeJoin 0 (key a) D.large := by
  have hn := twoUnit (p:=p) (by omega)
  simp [cubeJoin,large,shift,key,cubeOff,loc,skew,Prod.ext_iff]
  split_ands <;> (try field_simp) <;> ring

def transfer (hp : 5 ≤ p) (a : K × K × K) : FlatMap p ≃ FlatMap p :=
  Equiv.ofBijective (cubeTurn hp 0 (key a))
    (Finite.injective_iff_bijective.mp (cubeTurnInjective hp 0 _))

theorem shiftHolds (hp : 5 ≤ p) (a : K × K × K) (f : FlatMap p) :
    D.Holds f ↔ (D.shift a).Holds (transfer hp a f) := by
  have he (i j : CubeKey K) (e : cubeJoin 0 j (key a) = cubeJoin 0 (key a) i) :
      flatStable f i ↔ flatStable (transfer hp a f) j := by
    rw [flatStableTurn hp,flatStableTurn hp]
    change _ ↔ cubeTurn hp 0 j (cubeTurn hp 0 (key a) f) = cubeTurn hp 0 (key a) f
    rw [← cubeTurnJoin,e,cubeTurnJoin,(cubeTurnInjective hp 0 (key a)).eq_iff]
  exact and_congr (he _ _ (D.shiftSmall a)) (he _ _ (D.shiftLarge hp a))

abbrev Config (p : ℕ) [Fact p.Prime] := {D : Vertical (ZMod p) // D.Valid}

def moves (hp : 5 ≤ p) : Moves (K × K × K) (Config p) where
  act a v := ⟨v.val.shift a,v.property⟩
  unit v := ⟨0,Subtype.ext v.val.shiftZero⟩
  rebase a := ⟨Equiv.addLeft a,fun b v => Subtype.ext (v.val.shiftAdd hp a b)⟩

abbrev Entry (p : ℕ) [Fact p.Prime] := {t : Config p × FlatMap p // t.1.val.Holds t.2}

theorem entrySize (v : Config p) :
    Nat.card {t : Entry p // t.val.1=v} = Nat.card {f : FlatMap p // v.val.Holds f} := by
  apply Nat.card_congr
  refine ⟨fun t => ⟨t.val.val.2,(congrArg (fun v : Config p => v.val.Holds t.val.val.2) t.property).mp t.val.property⟩,
    fun f => ⟨⟨(v,f.val),f.property⟩,rfl⟩,fun t => ?_,fun _ => rfl⟩
  exact Subtype.ext (Subtype.ext (Prod.ext t.property.symm rfl))

theorem entryPower (hp : 5 ≤ p) : p^8 ∣ Nat.card (Entry p) := by
  apply (moves hp).byBlocks (fun t => t.val.1)
  · intro a v
    rw [entrySize,entrySize]
    exact (sameSize (transfer hp a) (v.val.shiftHolds hp a)).symm
  intro v
  have b : Nat.card ((moves hp).block v) = p^3 := by
    have inj : Injective (fun a => (moves hp).act a v) :=
      fun _ _ e => v.val.shiftInj v.property (congrArg Subtype.val e)
    refine (Nat.card_congr (Equiv.ofInjective _ inj)).symm.trans ?_
    simp
    ring
  rw [b,entrySize,show p^8=p^3*p^5 by ring]
  exact mul_dvd_mul (dvd_refl _) ((pow_dvd_pow p hp).trans (v.val.fixedPower v.property))

end Vertical
end
end GraphMatroidUltimate
