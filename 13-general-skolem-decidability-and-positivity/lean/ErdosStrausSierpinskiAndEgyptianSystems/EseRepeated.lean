module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseStrictFamilies

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- The factor 4y−p divides p² when the first two denominators agree. -/
theorem repeatedFactor {p x y : ℕ} (hp : 0 < p) (t : Triple 4 p x x y) :
    p < 4*y ∧ 4*y-p ∣ p^2 := by
  obtain ⟨hx,_,hy,e⟩ := t
  have g : 4*x*y = p*(x+2*y) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    nlinarith only [e]
  have h : p < 4*y := by
    by_contra! l
    nlinarith only [g,Nat.mul_le_mul_left x l,Nat.mul_pos hp hy]
  have j : p < 2*x := by
    by_contra! l
    nlinarith only [g,Nat.mul_le_mul_left (2*y) l,Nat.mul_pos hp hx]
  refine ⟨h,2*x-p,?_⟩
  have a : 4*y-p+p = 4*y := by omega
  have b : 2*x-p+p = 2*x := by omega
  nlinarith only [g,congrArg (fun u => u*(2*x-p)) a,congrArg (fun u => (4*y)*u) b,
    congrArg (fun u => p*u) b]

theorem noRepeated {p x y : ℕ} (hp : Nat.Prime p) (r : p % 4 = 1)
    (t : Triple 4 p x x y) : False := by
  obtain ⟨h,d⟩ := repeatedFactor hp.pos t
  obtain ⟨i,hi,v⟩ := (Nat.dvd_prime_pow hp).mp d
  have sq : p^2 % 4 = 1 := by rw [pow_two,Nat.mul_mod,r]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with e | e | e
  · rw [e,pow_zero] at v
    omega
  · rw [e,pow_one] at v
    omega
  · rw [e] at v
    omega

end Ese
