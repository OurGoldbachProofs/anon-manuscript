import Char2Symplectic.Suffixes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Jet
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Sandwich the fourth power between a singleton row and column.
On the other length-three chain N squared is a single outer product. -/
theorem singletonEntry (N U : End K V) (x a : V) (b l : V →ₗ[K] K)
    (nx : N x = 0) (ln : ∀ w, l (N w) = 0)
    (one : ∀ w, N (N w) = b w • a) :
    l (((N+U)^4) x) =
      b (U x)*l (U a) + l (U (N (U (U x)))) +
      l (U (U (N (U x)))) + l (U (U (U (U x)))) := by
  simp only [pow_succ',pow_zero,mul_apply_eq_comp,one_apply_eq_self,
    LinearMap.add_apply,map_add,ln,nx,zero_add]
  rw [one,map_smul,map_smul,smul_eq_mul]
  abel

theorem singletonFourth [CharP (End K V) 2]
    (N U : End K V) (x a : V) (b l : V →ₗ[K] K) (s : K)
    (nx : N x = 0) (ln : ∀ w, l (N w) = 0)
    (one : ∀ w, N (N w) = b w • a) (lx : l x = 1) :
    l (((N+U+s • (1 : End K V))^4) x) =
      b (U x)*l (U a) + l (U (N (U (U x)))) +
      l (U (U (N (U x)))) + l (U (U (U (U x)))) + s^4 := by
  have central : Commute (N+U) (s • (1 : End K V)) := by
    simp [Commute,SemiconjBy]
  rw [fourth _ _ central,smul_pow,one_pow,LinearMap.add_apply,map_add,
    singletonEntry N U x a b l nx ln one,LinearMap.smul_apply,
    one_apply_eq_self,map_smul,lx,smul_eq_mul,mul_one]

theorem twoChains {R : Type*} [Ring R] (N D : R) (h : N^2 = 0) :
    (N+D)^4 = (N*D+D*N)^2 + (N*D+D*N)*D^2 + D^2*(N*D+D*N) + D^4 := by
  have e : (N+D)^2 = N*D + D*N + D^2 := by
    rw [pow_two,add_mul,mul_add,mul_add,← pow_two,h,pow_two,zero_add,add_assoc]
  rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,e,pow_mul]
  noncomm_ring

/-- An exact failure of a scalar-only obstruction in the local
model. Take two opposite shift matrices on each length-two chain. -/
theorem localCancellation {R : Type*} [Ring R] [CharP R 2]
    (N B s : R) (n : N^2 = 0) (b : B^2 = 0)
    (opposite : N*B+B*N = 1)
    (c : Commute N s) (d : Commute B s) :
    (N+s^2*B+s)^2 = 0 := by
  rw [square _ _ (c.add_left ((Commute.pow_left (Commute.refl s) 2).mul_left d))]
  rw [pow_two (N+s^2*B),add_mul,mul_add,mul_add,← pow_two,n,
    ← pow_two,(d.symm.pow_left 2).mul_pow,b,mul_zero,zero_add,add_zero]
  rw [← mul_assoc N,(c.pow_right 2).eq,mul_assoc,mul_assoc,← mul_add,opposite,mul_one,
    CharTwo.add_self_eq_zero]

end Char2Symplectic.Jet
