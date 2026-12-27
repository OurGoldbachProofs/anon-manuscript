import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open NumberField IsCyclotomicExtension.Rat.Three

section
variable {K : Type*} [Field K]
variable {ζ : K} (hz : IsPrimitiveRoot ζ 3)
local notation "w" => hz.toInteger

theorem eisRelation : w^2 + w + 1 = 0 := eta_sq_add_eta_add_one hz

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
theorem eisPair (t : 𝓞 K) : ∃ i j : ℤ, t = i + j*w := by
  have ht : t ∈ Algebra.adjoin ℤ ({w} : Set (𝓞 K)) := by
    rw [← hz.integralPowerBasis_gen, hz.integralPowerBasis.adjoin_gen_eq_top]
    trivial
  induction ht using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl : x = w := h
    exact ⟨0,1,by simp⟩
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
    push_cast
    linear_combination (b : 𝓞 K)*d * eisRelation hz

theorem eisUnique [CharZero K] {i j k l : ℤ} (h : (i : 𝓞 K) + j*w = k + l*w) : i = k ∧ j = l := by
  have he : (i-k)^2 - (i-k)*(j-l) + (j-l)^2 = 0 := by
    apply Int.cast_injective (α := 𝓞 K)
    push_cast
    linear_combination ((i : 𝓞 K)-k-(j-l)*(w+1))*h +
      ((j : 𝓞 K)-l)^2 * eisRelation hz
  constructor <;> nlinarith [sq_nonneg (i-k), sq_nonneg (j-l), sq_nonneg (i-k-j+l)]

theorem eisCube (i j : ℤ) :
    ((i : 𝓞 K)+j*w)^3 = ((i^3+j^3-3*i*j^2 : ℤ) : 𝓞 K) +
      3*((i*j*(i-j) : ℤ) : 𝓞 K)*w := by
  push_cast
  linear_combination 3*(i : 𝓞 K)*j^2 * eisRelation hz +
    (j : 𝓞 K)^3 * hz.toInteger_cube_eq_one

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem eisUnit {b d : ℤ} (hb : IsCoprime b 3) {u : (𝓞 K)ˣ} {t : 𝓞 K}
    (ht : t^3 * u = b + 3*d*(w-1)) : u = 1 ∨ u = -1 := by
  obtain ⟨i,j,rfl⟩ := eisPair hz t
  rw [eisCube] at ht
  let A := i^3+j^3-3*i*j^2
  let B := i*j*(i-j)
  obtain ⟨r,s,h⟩ := hb
  have h0 : (r : 𝓞 K)*b + s*3 = 1 := by exact_mod_cast h
  have ht' : ((A : 𝓞 K) + 3*B*w) = (b + 3*d*(w-1)) * (↑u⁻¹ : 𝓞 K) := by
    rw [← ht, mul_assoc _ (u : 𝓞 K), Units.mul_inv, mul_one]
  have h3 : (3 : 𝓞 K) ∣ (↑u⁻¹ : 𝓞 K) - ↑(r*A) := by
    refine ⟨(s : 𝓞 K)*↑u⁻¹ + r*B*w - r*d*(w-1)*↑u⁻¹,?_⟩
    push_cast
    linear_combination -(r : 𝓞 K)*ht' - (↑u⁻¹ : 𝓞 K)*h0
  have hl : (w - 1)^2 ∣ (3 : 𝓞 K) := by
    refine ⟨-w^2, ?_⟩
    linear_combination w^2 * eisRelation hz - 3 * hz.toInteger_cube_eq_one
  have hs := eq_one_or_neg_one_of_unit_of_congruent hz u⁻¹ ⟨r*A,hl.trans h3⟩
  rcases hs with h|h
  · exact .inl (by simpa using congrArg Inv.inv h)
  · exact .inr (by simpa [inv_neg] using congrArg Inv.inv h)

include hz in
theorem eisParam {b d m : ℤ} (hb : IsCoprime b (3*d))
    (hn : b^2-9*b*d+27*d^2 = m^3) :
    ∃ i j : ℤ, b-3*d = i^3+j^3-3*i*j^2 ∧ d = i*j*(i-j) := by
  let _ := IsCyclotomicExtension.Rat.three_pid K
  let A : 𝓞 K := b + 3*d*(w-1)
  let B : 𝓞 K := b + 3*d*(-w-2)
  have hab : A*B = (m : 𝓞 K)^3 := by
    have hn' : (b : 𝓞 K)^2-9*b*d+27*d^2 = (m : 𝓞 K)^3 := by exact_mod_cast hn
    unfold A B
    linear_combination hn' - 9*(d : 𝓞 K)^2 * eisRelation hz
  have h1 : IsCoprime A (3*(d : 𝓞 K)) := by
    have hh : IsCoprime (b : 𝓞 K) (3*(d : 𝓞 K)) := by exact_mod_cast hb.intCast (R := 𝓞 K)
    exact (hh.symm.add_mul_left_right (w-1)).symm
  have h2 : IsCoprime A ((A-B)^2) := by
    have ht : (A-B)^2 = -(3 * (3*(d : 𝓞 K))^2) := by
      unfold A B
      linear_combination 36*(d : 𝓞 K)^2 * eisRelation hz
    rw [ht]
    exact (h1.of_mul_right_left.mul_right h1.pow_right).neg_right
  have hcp : IsCoprime A B := by
    rw [sq] at h2
    have h3 := h2.of_mul_right_left
    rw [show A-B = -B+A*1 by ring,IsCoprime.add_mul_left_right_iff] at h3
    simpa using h3.neg_right
  obtain ⟨t,u,ht⟩ := exists_associated_pow_of_mul_eq_pow' hcp hab
  have hcube : ∃ z : 𝓞 K, A = z^3 := by
    rcases eisUnit hz hb.of_mul_right_left ht with rfl|rfl
    · exact ⟨t,by simpa using ht.symm⟩
    · exact ⟨-t,by rw [(show Odd 3 by decide).neg_pow]; simpa using ht.symm⟩
  obtain ⟨z,hz'⟩ := hcube
  obtain ⟨i,j,rfl⟩ := eisPair hz z
  rw [eisCube] at hz'
  have hcoeff : ((b-3*d : ℤ) : 𝓞 K) + ((3*d : ℤ) : 𝓞 K)*w =
      ((i^3+j^3-3*i*j^2 : ℤ) : 𝓞 K) + ((3*(i*j*(i-j)) : ℤ) : 𝓞 K)*w := by
    unfold A at hz'
    push_cast at hz' ⊢
    linear_combination hz'
  obtain ⟨h4,h5⟩ := eisUnique hz hcoeff
  exact ⟨i,j,h4,by linarith⟩

end

end Ufc
