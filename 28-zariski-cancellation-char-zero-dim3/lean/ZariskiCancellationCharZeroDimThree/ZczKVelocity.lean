import ZariskiCancellationCharZeroDimThree.ZczKDubouloz
import ZariskiCancellationCharZeroDimThree.ZczKOpenChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable (k : Type) [Field k] [CharZero k]

def velocity : P k :=
  4 * (-MvPolynomial.X 2^3) * (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 3)

theorem velocity_ne : velocity k ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = 3 then (0:k) else 1)) h
  simp [velocity, map_ofNat] at he

theorem moving :
    ∃ D : Vec k (A k), IsLND D ∧ D (x k) = ev k (velocity k) ∧ D (x k) ≠ 0 := by
  let : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  obtain ⟨D,hd,hx,-⟩ := dubouloz k
  have h : D (x k) = ev k (velocity k) := by
    rw [hx,velocity,map_mul,map_mul,map_ofNat,map_neg,map_pow,map_add,map_mul,
      evX,evX,evX,evX]
    rfl
  exact ⟨D,hd,h,fun hn => velocity_ne k (ev_inj (h.symm.trans (hn.trans (map_zero _).symm)))⟩

end

end ZariskiCancellationCharZeroDimThree.Cubic
