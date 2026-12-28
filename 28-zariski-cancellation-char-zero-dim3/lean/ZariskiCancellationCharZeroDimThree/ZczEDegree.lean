import ZariskiCancellationCharZeroDimThree.ZczEInvariants
import Mathlib.Algebra.Polynomial.Degree.Domain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

variable [IsDomain A] {φ : A →ₐ[k] Polynomial A}

theorem expDegree_mul (h : IsExpMap φ) {a b : A} (hne : a * b ≠ 0) :
    (φ (a * b)).natDegree = (φ a).natDegree + (φ b).natDegree := by
  have nz : φ a * φ b ≠ 0 := by
    rw [← map_mul]
    exact fun he => hne (expMap_injective h (he.trans (map_zero φ).symm))
  rw [map_mul, Polynomial.natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]

theorem expFixed_factorial (h : IsExpMap φ) {a b : A} (hne : a * b ≠ 0) :
    a * b ∈ expFixed φ ↔ a ∈ expFixed φ ∧ b ∈ expFixed φ := by
  simp only [expFixed_iff_natDegree h, expDegree_mul h hne, Nat.add_eq_zero_iff]

theorem unit_mem_expFixed (h : IsExpMap φ) {a : A} (ha : IsUnit a) : a ∈ expFixed φ := by
  obtain ⟨b, hab⟩ := ha.exists_right_inv
  have nz : a * b ≠ 0 := by rw [hab]; exact one_ne_zero
  exact ((expFixed_factorial h nz).mp (by rw [hab]; exact (expFixed φ).one_mem)).1

theorem expFixed_root (h : IsExpMap φ) {a : A} (n : ℕ) (hn : 0 < n)
    (ha : a ^ n ∈ expFixed φ) : a ∈ expFixed φ := by
  by_cases hz : a = 0
  · rw [hz]
    exact (expFixed φ).zero_mem
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at ha
  exact ((expFixed_factorial h (mul_ne_zero (pow_ne_zero m hz) hz)).mp ha).2

theorem ML_exp_factorial {a b : A} (hne : a * b ≠ 0) :
    a * b ∈ ML_exp k A ↔ a ∈ ML_exp k A ∧ b ∈ ML_exp k A := by
  constructor
  · intro h
    have hr (ψ : A →ₐ[k] Polynomial A) (hψ : IsExpMap ψ) :=
      (expFixed_factorial hψ hne).mp (ML_exp_le_fixed hψ h)
    exact ⟨(mem_ML_exp a).mpr fun ψ hψ => (hr ψ hψ).1,
      (mem_ML_exp b).mpr fun ψ hψ => (hr ψ hψ).2⟩
  · exact fun ⟨ha, hb⟩ => (ML_exp k A).mul_mem ha hb

theorem unit_mem_ML_exp {a : A} (ha : IsUnit a) : a ∈ ML_exp k A :=
  (mem_ML_exp a).mpr fun _ h => unit_mem_expFixed h ha

end ZariskiCancellationCharZeroDimThree
