import Char2Symplectic.Length

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The normalized numerator at a zero self-response vertex has a
scalar image of the cyclic input. Polynomial recurrence plus
injectivity transfers a product relation back to vectors. -/
theorem vectorTransfer (N : V →ₗ[K] K[X]) (injective : Function.Injective N)
    (v u : V) (p : K[X]) (c k : K) (ne : k ≠ 0)
    (hu : N u = C k*p) (hv : N v = C c*p) :
    v = (c/k) • u := by
  apply injective
  rw [hv,map_smul,hu,smul_eq_C_mul,← mul_assoc,← map_mul,div_mul_cancel₀ _ ne]

theorem consecutiveTransfer (Z : V →ₗ[K] V) (u v r s : V)
    (c d : K) (hc : c ≠ 0) (hr : u = c • r) (hs : v = d • s)
    (poly : Z u = v) : Z r = (d/c) • s := by
  apply (smul_right_injective _ hc : Function.Injective (fun x : V => c • x))
  change c • Z r = c • (d/c) • s
  rw [← map_smul,← hr,poly,hs,smul_smul,mul_div_cancel₀ _ hc]

/-- In a directed triangle with an arbitrary centre, consider the
second of the two ordinary vertices in the selected cyclic order.
A zero intervening degree would leave the first coefficient of the
propagated column equal to zero. -/
theorem petalEnd {x y z prev : ℕ} (vx : 2 ≤ x) (vy : 2 ≤ y)
    (cover : x+y+z = 4) (hp : 2 ≤ prev)
    (A : V →ₗ[K] V) (b : V) (nz : b ≠ 0)
    (constant : z = 0 → A = LinearMap.id)
    (compareOrder : 1 < prev → A b = 0) : False := by
  have zero : z = 0 := by omega
  apply nz
  have h := compareOrder hp
  rwa [constant zero,LinearMap.id_apply] at h

end Char2Symplectic.Network
