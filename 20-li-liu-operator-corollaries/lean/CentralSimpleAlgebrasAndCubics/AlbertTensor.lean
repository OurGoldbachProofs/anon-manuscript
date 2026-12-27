import CentralSimpleAlgebrasAndCubics.AlbertSkew

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Albert

open scoped TensorProduct
open TensorProduct

noncomputable section
variable {F : Type*} [Field F] {a b c d : F}

abbrev Q (a b : F) := QuaternionAlgebra F a 0 b

abbrev Pair (a b c d : F) := Q a b ⊗[F] Q c d

def conjugate (a b : F) : Q a b →ₗ[F] Q a b where
  toFun := star
  map_add' := star_add
  map_smul' := QuaternionAlgebra.star_smul

def tau (a b c d : F) : Pair a b c d →ₗ[F] Pair a b c d :=
  TensorProduct.map (conjugate a b) (conjugate c d)

theorem tau_pure (p : Q a b) (q : Q c d) :
    tau a b c d (p ⊗ₜ[F] q) = star p ⊗ₜ[F] star q := rfl

theorem tau_reverse (u v : Pair a b c d) :
    tau a b c d (u * v) = tau a b c d v * tau a b c d u := by
  induction u using TensorProduct.inductionOn with

  | add u w hu hw => rw [add_mul, map_add, hu, hw, map_add, mul_add]
  | tmul p q =>
    induction v using TensorProduct.inductionOn with

    | add v w hv hw => rw [mul_add, map_add, hv, hw, map_add, add_mul]
    | tmul s t => simp only [Algebra.TensorProduct.tmul_mul_tmul, tau_pure, star_mul]

@[instance_reducible]
def pairInvolution (a b c d : F) : StarRing (Pair a b c d) where
  star := tau a b c d
  star_involutive := by
    intro u
    induction u using TensorProduct.inductionOn with

    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul p q => rw [tau_pure, tau_pure, star_star, star_star]
  star_mul := tau_reverse
  star_add := map_add _

def plus (p : Q a b) (q : Q c d) : Pair a b c d :=
  (p ⊗ₜ[F] 1) + (1 ⊗ₜ[F] q)

theorem plus_zero {p : Q a b} {q : Q c d} (hp : p.re = 0) (hq : q.re = 0) :
    plus p q = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have l := congrArg (TensorProduct.rid F (Q a b))
      (congrArg (TensorProduct.map (LinearMap.id (R := F) (M := Q a b))
        (QuaternionAlgebra.reₗ c 0 d)) h)
    have r := congrArg (TensorProduct.lid F (Q c d))
      (congrArg (TensorProduct.map (QuaternionAlgebra.reₗ a 0 b)
        (LinearMap.id (R := F) (M := Q c d))) h)
    constructor
    · simpa [plus, QuaternionAlgebra.reₗ, hq] using l
    · simpa [plus, QuaternionAlgebra.reₗ, hp] using r
  · rintro ⟨rfl, rfl⟩
    simp [plus]

theorem split_quaternion (p : Q a b) :
    ∃ (x : F) (u : Q a b), u.re = 0 ∧ p = x • (1 : Q a b) + u ∧
      star p = x • (1 : Q a b) - u := by
  refine ⟨p.re, p.im, rfl, ?_, ?_⟩ <;> ext <;> simp

theorem tuple_pure (z : Pair a b c d) :
    ∃ (p : Q a b) (q : Q c d), p.re = 0 ∧ q.re = 0 ∧
      z - tau a b c d z = plus p q := by
  induction z using TensorProduct.inductionOn with

  | add s t hs ht =>
    obtain ⟨p, q, hp, hq, e⟩ := hs
    obtain ⟨u, v, hu, hv, f⟩ := ht
    refine ⟨p + u, q + v, by simp [hp, hu], by simp [hq, hv], ?_⟩
    rw [map_add, add_sub_add_comm, e, f]
    simp only [plus, add_tmul, tmul_add]
    abel
  | tmul s t =>
    obtain ⟨x, p, hp, e, g⟩ := split_quaternion s
    obtain ⟨y, q, hq, f, h⟩ := split_quaternion t
    refine ⟨y • p + y • p, x • q + x • q, by simp [hp], by simp [hq], ?_⟩
    rw [tau_pure, g, h, e, f]
    simp only [plus, add_tmul, tmul_add, sub_tmul, tmul_sub, smul_tmul y p,
      smul_tmul x (1 : Q a b) q]
    abel

def square (p : Q a b) : F := a*p.imI^2 + b*p.imJ^2 - a*b*p.imK^2

theorem pure_square {p : Q a b} (hp : p.re = 0) :
    p * p = algebraMap F (Q a b) (square p) := by
  ext <;> simp [square, QuaternionAlgebra.algebraMap_eq, hp] <;> ring

theorem product {p : Q a b} {q : Q c d} (hp : p.re = 0) (hq : q.re = 0) :
    plus p q * plus p (-q) = algebraMap F (Pair a b c d) (square p - square q) := by
  rw [plus, plus, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    mul_neg q q, pure_square hp, pure_square hq, map_sub, Algebra.TensorProduct.algebraMap_apply]
  rw [tmul_neg, tmul_neg, Algebra.algebraMap_eq_smul_one (A := Q c d), ← smul_tmul,
    ← Algebra.algebraMap_eq_smul_one]
  abel

theorem plus_commute {p : Q a b} {q : Q c d} (hp : p.re = 0) (hq : q.re = 0) :
    Commute (plus p q) (plus p (-q)) := by
  rw [commute_iff_eq, product hp hq]
  have h := product hp (show (-q).re = 0 by simp [hq])
  rw [neg_neg, show square (-q) = square q by simp [square]] at h
  exact h.symm

end

end Albert
end CentralSimpleAlgebrasAndCubics

