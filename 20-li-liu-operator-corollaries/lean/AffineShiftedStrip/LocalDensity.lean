import AffineShiftedStrip.AffineOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Affine
open scoped Classical
open IsLocalRing

variable {R : Type*} [CommRing R]

section Residue
variable [IsLocalRing R]
theorem star_complement (x : R) :
    starUnit x = 1 - (if residue R x = 0 then (1:ℝ) else 0) := by
  by_cases h : residue R x = 0
  · have hn : ¬ IsUnit x := by rw [← residue_ne_zero_iff_isUnit]; exact not_not.mpr h
    simp [starUnit,h,hn]
  · simp [starUnit,h,(residue_ne_zero_iff_isUnit x).mp h]


variable [Fintype (ResidueField R)]
def size (R : Type*) [CommRing R] [IsLocalRing R] [Fintype (ResidueField R)] : ℝ :=
  Fintype.card (ResidueField R)

theorem size_gt : 1 < size R := by
  unfold size
  exact_mod_cast Fintype.one_lt_card

end Residue

variable [Fintype R]

def intersection (s t : R) : ℝ :=
  ∑ x, starUnit x * starUnit (s * x + t)

theorem J_eq (p s : Rˣ) (t : R) :
    J (perm p s t) = intersection (↑s) t := by
  apply sum_congr rfl
  intro x _
  change starUnit x * starUnit (↑p⁻¹ * (↑s * x + t)) = _
  by_cases hu : IsUnit (↑s * x + t) <;> simp [starUnit, IsUnit.mul_iff, hu]

/-- Residue fibers have equal mass, by translation. -/
theorem fiber_mass {K : Type*} [CommRing K] [Fintype K] (ρ : R →+* K)
    (onto : Function.Surjective ρ) (a : K) :
    (∑ x : R, if ρ x = a then (1:ℝ) else 0) =
      Fintype.card R / (Fintype.card K : ℝ) := by
  have e (b : K) : (∑ x, if ρ x = a then (1:ℝ) else 0) =
      ∑ x, if ρ x = b then (1:ℝ) else 0 := by
    obtain ⟨y, hy⟩ := onto (b - a)
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => ?_)
    have iff' : ρ x = a ↔ ρ x + (b - a) = b := by
      constructor <;> intro h <;> linear_combination h
    change _ = (if ρ (x + y) = b then (1:ℝ) else 0)
    rw [map_add,hy,iff']
  apply (eq_div_iff (by positivity : (Fintype.card K : ℝ) ≠ 0)).mpr
  rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  rw [sum_congr rfl (fun b _ => e b), sum_comm]
  simp

variable [IsLocalRing R] [Fintype (ResidueField R)]

theorem phi_local :
    phi R = Fintype.card R * (1 - 1 / size R) := by
  simp only [phi, star_complement, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, fiber_mass _ residue_surjective]
  unfold size
  ring

def hit (t : R) : ℝ := if residue R t = 0 then 1 else 0

def density (t : R) : ℝ := (1 - (2 - hit t) / size R) / (1 - 1 / size R)^2

theorem local_count (s t : R) (hs : IsUnit s) :
    intersection s t = Fintype.card R * (1 - (2 - hit t) / size R) := by
  let k := residue R
  have hs' : k s ≠ 0 := (residue_ne_zero_iff_isUnit s).mpr hs
  have hp (x : R) :
      starUnit x * starUnit (s * x + t) =
        1 - (if k x = 0 then (1:ℝ) else 0) -
        (if k x = -(k t) / k s then (1:ℝ) else 0) +
        hit t * (if k x = 0 then (1:ℝ) else 0) := by
    have hf : k (s * x + t) = 0 ↔ k x = -(k t) / k s := by
      rw [map_add, map_mul, add_eq_zero_iff_eq_neg, eq_div_iff hs', mul_comm]
    simp only [star_complement, hit, ← show k = residue R from rfl]
    by_cases h : k x = 0
    · by_cases ht : k t = 0
      · simp [h,ht]
      · have ne := (div_ne_zero (neg_ne_zero.mpr ht) hs').symm
        simp [h,ht,ne]
    · rw [hf]
      simp [h]
  unfold intersection
  simp only [hp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul,mul_one, ← mul_sum]
  unfold k size
  rw [fiber_mass _ residue_surjective, fiber_mass _ residue_surjective]
  ring

theorem local_density (s t : R) (hs : IsUnit s) :
    intersection s t = phi R ^ 2 / Fintype.card R * density t := by
  rw [local_count s t hs, phi_local, density]
  have h := size_gt (R := R)
  have hp : 0 < size R := by linarith
  have hn : 0 < 1 - 1 / size R := sub_pos.mpr ((div_lt_one hp).mpr h)
  have hc : (0 : ℝ) < Fintype.card R := by positivity
  generalize (1 - 1 / size R) = d at *
  field_simp

section Product

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, CommRing (A i)]

theorem star_product (x : ∀ i, A i) : starUnit x = ∏ i, starUnit (x i) := by
  by_cases h : IsUnit x
  · have hu := Pi.isUnit_iff.mp h
    simp [starUnit,h,hu]
  · have h' := h
    rw [Pi.isUnit_iff] at h'
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    rw [prod_eq_zero (mem_univ i) (by simp [starUnit,hi])]
    simp [starUnit,h]

variable [DecidableEq ι] [∀ i, Fintype (A i)]

theorem phi_product :
    phi (∀ i, A i) = ∏ i, phi (A i) := by
  unfold phi
  rw [Fintype.prod_sum (κ := A) (fun _ => starUnit)]
  exact sum_congr rfl (fun x _ => star_product x)

theorem intersection_product (s t : ∀ i, A i) :
    intersection s t = ∏ i, intersection (s i) (t i) := by
  unfold intersection
  rw [Fintype.prod_sum (κ := A) (fun i x => starUnit x * starUnit (s i * x + t i))]
  apply sum_congr rfl
  intro x _
  rw [star_product,star_product,prod_mul_distrib]
  rfl

variable [∀ i, IsLocalRing (A i)] [∀ i, Fintype (ResidueField (A i))]

theorem crt_intersection (p s : (∀ i, A i)ˣ) (t : ∀ i, A i) :
    J (perm p s t) =
      phi (∀ i, A i) ^ 2 / Fintype.card (∀ i, A i) * ∏ i, density (t i) := by
  rw [J_eq, intersection_product, phi_product, Fintype.card_pi, Nat.cast_prod,
    ← prod_pow, ← prod_div_distrib, ← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => local_density _ _ (Pi.isUnit_iff.mp s.isUnit i))

theorem crt_degree (p s : (∀ i, A i)ˣ) (t : ∀ i, A i)
    (q d : ℕ) (hcard : Fintype.card (∀ i, A i) = q ^ d) :
    J (perm p s t) =
      ((q:ℝ)^d)⁻¹ * phi (∀ i, A i) ^ 2 * ∏ i, density (t i) := by
  rw [crt_intersection,hcard,Nat.cast_pow,div_eq_inv_mul]

end Product
end Affine
end AffineShiftedStrip
