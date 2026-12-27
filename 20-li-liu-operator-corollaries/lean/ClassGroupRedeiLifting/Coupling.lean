import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Coupling
open LinearMap Module
abbrev F := ZMod 2
variable {X Y Z V : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V]

/-- An added prime contributes one variable for the class group or two for
elliptic descent. Its new equations read v = a(x) in these coordinates. -/
structure Leaf (A : X →ₗ[F] Z) (B : Y →ₗ[F] (Z × V)) where
  chart : Y ≃ₗ[F] (X × V)
  a : X →ₗ[F] V
  feedback : V →ₗ[F] Z
  bottom : ∀ y, (B y).2 = (chart y).2 - a (chart y).1
  top : ∀ y, (B y).1 = A (chart y).1 + feedback (B y).2

variable {A : X →ₗ[F] Z} {B : Y →ₗ[F] (Z × V)}

theorem old_equations (L : Leaf A B) (y : Y) :
    B y = 0 ↔ A (L.chart y).1 = 0 ∧ (L.chart y).2 = L.a (L.chart y).1 := by
  constructor
  · intro h
    have f := L.top y
    have g := L.bottom y
    rw [h] at f g
    exact ⟨by simpa using f.symm,sub_eq_zero.mp g.symm⟩
  rintro ⟨h,g⟩
  have z : (B y).2 = 0 := by rw [L.bottom,g,sub_self]
  exact Prod.ext (by rw [L.top,h,z,map_zero,add_zero];rfl) z

def pull (L : Leaf A B) : ker B →ₗ[F] ker A where
  toFun y := ⟨(L.chart y).1,((old_equations L _).mp y.property).1⟩
  map_add' y z := by apply Subtype.ext; simp
  map_smul' c y := by apply Subtype.ext; simp

theorem bijective (L : Leaf A B) : Function.Bijective (pull L) := by
  constructor
  · intro u v e
    have p : (L.chart u).1 = (L.chart v).1 := congrArg Subtype.val e
    apply Subtype.ext
    apply L.chart.injective
    apply Prod.ext p
    rw [((old_equations L _).mp u.property).2,((old_equations L _).mp v.property).2,p]
  intro x
  let y := L.chart.symm (x,L.a x)
  have g : L.chart y = (x.val,L.a x) := L.chart.apply_symm_apply _
  have b : B y = 0 := (old_equations L _).mpr (by rw [g]; exact ⟨x.property,rfl⟩)
  refine ⟨⟨y,b⟩,Subtype.ext ?_⟩
  exact congrArg Prod.fst g

theorem invariant (L : Leaf A B) : finrank F (ker B) = finrank F (ker A) :=
  (LinearEquiv.ofBijective (pull L) (bijective L)).finrank_eq

/-- The diagonal subspace is forced by the two Monsky blocks at primes
congruent to one modulo four, even when the dyadic bits vary. -/
def monsky (P D : X →ₗ[F] X) : X × X →ₗ[F] X × X :=
  let a := LinearMap.fst F X X
  let b := LinearMap.snd F X X
  let d := D.comp (a+b)
  (P.comp a + d).prod (P.comp b + d)

theorem monsky_bound [Module.Finite F X] (P D : X →ₗ[F] X) :
    finrank F (ker P) ≤ finrank F (ker (monsky P D)) := by
  let f : ker P →ₗ[F] ker (monsky P D) :=
    { toFun := fun x => ⟨(x.val,x.val),by
        have g : P x.val = 0 := x.property
        change (P x.val + D (x.val+x.val),P x.val + D (x.val+x.val)) = 0
        have z : x.val + x.val = 0 := by
          simpa only [add_smul,one_smul,zero_smul] using congrArg (fun t : F => t • x.val)
            (CharTwo.add_self_eq_zero (1:F))
        rw [z,g,map_zero,add_zero];rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := f)
    (fun _ _ h => Subtype.ext (congrArg (fun z : ker (monsky P D) => z.val.1) h))

theorem short_exact (r m t : ℕ) (kummer : r = m + 2*t) (minimal : r ≤ 1) :
    t = 0 ∧ m = r := by omega

theorem shared_conflict (x y : ℕ) (cx : x ≤ 1) (cy : y ≤ 1)
    (full : x+y = 2) (s : ℕ) (loss : 2*(x+y) ≤ s+2) : x = 1 ∧ y = 1 ∧ 2 ≤ s := by omega

end Coupling

end ClassGroupRedeiLifting
