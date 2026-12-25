import GraphMatroidExtCore.NonAbelianRainbow

namespace GraphMatroidExt
open Function
variable {G D : Type*} [Group G] [Group D]

structure TwistSystem (G D : Type*) [Group G] [Group D] where
  K : Subgroup G
  invariant : ∀ (s : G →* G) (x : G), x ∈ K → s x ∈ K
  t : D → G →* G
  central : ∀ d x, t d x ∈ Subgroup.center G
  small : ∀ d x, t d x ∈ K
  kill : ∀ d x, x ∈ K → t d x = 1
  unit : ∀ x, t 1 x = 1
  add : ∀ a b x, t (a*b) x = t b x * t a x
  faithful : ∀ d, (∀ x, t d x = 1) → d = 1

variable (T : TwistSystem G D)
def twist (d : D) (f : G →* G) : G →* G where
  toFun x := f x * T.t d x
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,map_mul,mul_assoc,mul_assoc, ← mul_assoc (T.t d x),
      ← Subgroup.mem_center_iff.mp (T.central d x) (f y),mul_assoc]

theorem twistPreserves [Finite G] (s f : G →* G) (d : D) (h : passes s f) :
    passes s (twist T d f) := by
  let b : T.K → T.K := fun k => ⟨s k / f k,
    T.K.div_mem (T.invariant s _ k.property) (T.invariant f _ k.property)⟩
  have hi : Injective b := fun _ _ he => Subtype.ext (h (congrArg Subtype.val he))
  apply (separate _ _).mpr
  intro x hx
  change s x = f x * T.t d x at hx
  obtain ⟨k,hk⟩ := Finite.injective_iff_surjective.mp hi ⟨T.t d x,T.small d x⟩
  have he : s k.val / f k.val = T.t d x := congrArg Subtype.val hk
  have e : s k.val = T.t d x * f k.val := div_eq_iff_eq_mul.mp he
  have hh : x / k.val = 1 := by
    apply (separate _ _).mp h
    rw [map_div,map_div,hx,e,Subgroup.mem_center_iff.mp (T.central d x) (f x),
      ← Subgroup.mem_center_iff.mp (T.central d x) (f k.val)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [← Subgroup.mem_center_iff.mp (T.central d x) (f x)]
    group
  rw [T.kill d x ((div_eq_one.mp hh).symm ▸ k.property), mul_one] at hx
  exact (separate _ _).mp h x hx

theorem twistMultiple [Finite G] [Finite D] (T : TwistSystem G D) (S : Set (G →* G)) :
    Nat.card D ∣ Nat.card (HomPart S) := by
  let _ : Finite (HomPart S) := Finite.of_injective (fixedToHom S).symm (fixedToHom S).symm.injective
  let act (d : D) (f : HomPart S) : HomPart S :=
    ⟨twist T d f.val, fun s hs => twistPreserves T s f.val d (f.property s hs)⟩
  let _ : MulAction D (HomPart S) := {
    smul := act
    one_smul := fun f => Subtype.ext (MonoidHom.ext fun x => by
      change f.val x * T.t 1 x = f.val x
      rw [T.unit,mul_one])
    mul_smul := fun a b f => Subtype.ext (MonoidHom.ext fun x => by
      change f.val x * T.t (a*b) x = f.val x * T.t b x * T.t a x
      rw [T.add,mul_assoc]) }
  apply actionMultiple
  intro f d h
  apply T.faithful
  intro x
  have he : f.val x * T.t d x = f.val x := congrArg (fun u : HomPart S => u.val x) h
  exact mul_left_cancel (he.trans (mul_one _).symm)

theorem extraPrime [Finite G] [Finite D] {p : ℕ} [Fact p.Prime]
    (T : TwistSystem G D) (S : Set (G →* G)) (h : IsPGroup p G) (hp : p ∣ Nat.card D) :
    Nat.card G * p ∣ Nat.card {u // accepts S u} := by
  rw [unsplit]
  apply Nat.mul_dvd_mul_left
  exact Nat.modEq_zero_iff_dvd.mp ((fixedHomCongruence S h).trans
    (hp.trans (twistMultiple T S)).modEq_zero_nat)

end GraphMatroidExt
