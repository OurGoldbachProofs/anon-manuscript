module
public import QuarticDelPezzoAndKummerBrauerManin.QdpCocycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G)

def flip (g : G) (i : Slot) : ℤ := (1-A.s g i) / 2

theorem twice_flip (g : G) (i : Slot) : 2 * flip A g i = 1 - A.s g i := by
  unfold flip
  rcases A.unit g i with h | h <;> rw [h] <;> norm_num

theorem total_flip (g : G) : (∑ i, flip A g i) % 2 = 0 := by
  have h := A.even g
  simp only [← twice_flip, ← Finset.mul_sum] at h
  omega

def parity (v : Slot → ℤ) : Word := fun i => (v i : Bit)

theorem parity_eq (x y : ℤ) : (x : Bit) = y ↔ x % 2 = y % 2 := by
  rw [ZMod.intCast_eq_intCast_iff]
  rfl

theorem parity_zero (x : ℤ) : (x : Bit) = 0 ↔ x % 2 = 0 := by
  simpa using parity_eq x 0

def normRow (g : G) : Word →ₗ[Bit] Bit where
  toFun a := ∑ i, (flip A g i : Bit) * a i
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum, mul_left_comm]

theorem row_on_parity (g : G) (v : Slot → ℤ) :
    normRow A g (parity v) = ((∑ i, flip A g i * v i : ℤ) : Bit) := by
  simp [normRow, parity]

theorem row_one (g : G) : normRow A g 1 = 0 := by
  have : parity (fun _ => 1) = 1 := by ext; simp [parity]
  rw [← this, row_on_parity, parity_zero]
  simpa only [mul_one] using total_flip A g

variable {A} {z : Chain G} {v : Slot → ℤ}

theorem Integrates.stable (hv : Integrates A z v) (g : G) (i : Slot) :
    parity v (A.p g i) = parity v i := by
  unfold parity
  rw [parity_eq, hv g i]
  rcases A.unit g i with h | h <;> rw [h] <;> omega

theorem Integrates.sum (hv : Integrates A z v) (g : G) :
    ∑ i, flip A g i * v i = ∑ i, z g i := by
  have e : ∑ i, (2 * (flip A g i * v i)) = ∑ i, (v i - v (A.p g i) + 2*z g i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, twice_flip, hv g i]
    ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp, sub_self, zero_add, ← Finset.mul_sum] at e
  omega

theorem Integrates.to_cycle (hv : Integrates A z v) (he : ∀ g, normRow A g (parity v) = 0) :
    Cocycle A z := by
  constructor
  · intro g h i
    have t := hv (g*h) i
    rw [A.perm, A.twist, hv g, hv h] at t
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination -t
  · intro g
    rw [← hv.sum, ← parity_zero, ← row_on_parity]
    exact he g

end Qdp
