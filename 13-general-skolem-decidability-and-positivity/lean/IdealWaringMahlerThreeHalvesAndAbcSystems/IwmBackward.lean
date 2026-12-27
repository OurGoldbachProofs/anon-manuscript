module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmOrbit
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPigeonhole

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem backwards {p q i j : ℕ} {x t δ : ℝ} (hq : 0 < q) (hp : q < p) (hx : 0 < x)
    (margin : p*t + q*δ ≤ 1) (spread : |frac p q x j - frac p q x i| < t)
    (close : |frac p q x (j+1) - frac p q x (i+1)| < δ) :
    |frac p q x j - frac p q x i| < δ ∧
    p*(whole p q x j - whole p q x i) = q*(whole p q x (j+1) - whole p q x (i+1)) := by
  let z := whole p q x
  let f := frac p q x
  have h (n : ℕ) : (q:ℝ)*((z (n+1):ℝ) + f (n+1)) = p*((z n:ℝ) + f n) := by
    rw [decomposition hx.le, decomposition hx.le, orbit_step hq]
  have he : ((p*z j+q*z (i+1):ℕ):ℝ) - ↑(p*z i+q*z (j+1):ℕ) =
      q*(f (j+1)-f (i+1)) - p*(f j-f i) := by
    push_cast
    linarith only [h i,h j]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp' : (q:ℝ) < p := by exact_mod_cast hp
  have eq : p*z j+q*z (i+1) = p*z i+q*z (j+1) := by
    apply nat_near
    rw [he]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_mul,abs_mul,abs_of_pos hq',abs_of_pos (hq'.trans hp')]
    exact (add_lt_add (mul_lt_mul_of_pos_left close hq')
      (mul_lt_mul_of_pos_left spread (hq'.trans hp'))).trans_le (by linarith)
  rw [eq, sub_self, eq_comm, sub_eq_zero] at he
  constructor
  · have hh := congrArg abs he
    rw [abs_mul,abs_mul,abs_of_pos hq',abs_of_pos (hq'.trans hp')] at hh
    apply (mul_lt_mul_iff_right₀ hq').mp
    exact (mul_le_mul_of_nonneg_right hp'.le (abs_nonneg _)).trans_lt
      (hh ▸ mul_lt_mul_of_pos_left close hq')
  · change p*(z j-z i) = q*(z (j+1)-z (i+1))
    rw [Nat.mul_sub, Nat.mul_sub]
    omega

end Iwm
