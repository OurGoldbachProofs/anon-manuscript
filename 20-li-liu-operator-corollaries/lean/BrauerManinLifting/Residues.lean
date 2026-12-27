import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Residues
open Module
variable {p : ℕ} [Fact p.Prime]

def moment (t : ZMod p → ZMod p) : ZMod p := ∑ i, i * t i

def delta (p : ℕ) [Fact p.Prime] : (ZMod p → ZMod p) →ₗ[ZMod p] (ZMod p → ZMod p) where
  toFun z i := z i - z (i+1)
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp [mul_sub]

def traceMap (p : ℕ) [Fact p.Prime] : (ZMod p → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun z := ∑ i, z i
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]

theorem kernel :
    LinearMap.ker (delta p) = (ZMod p) ∙ (fun _ : ZMod p => (1 : ZMod p)) := by
  ext z
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro h
    have e (j : ZMod p) : z j = z (j+1) := sub_eq_zero.mp (congrFun h j)
    have g (n : ℕ) : z n = z 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,← e,ih]
    refine ⟨z 0,?_⟩
    ext j
    simpa using (g j.val).symm
  rintro ⟨a,rfl⟩
  ext
  simp [delta]

theorem exactness (t : ZMod p → ZMod p) :
    (∃ z, delta p z = t) ↔ ∑ i, t i = 0 := by
  have le : LinearMap.range (delta p) ≤ LinearMap.ker (traceMap p) := by
    rintro _ ⟨z,rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i, (z i - z (i+1)) = 0
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) z).symm
  have onto : LinearMap.range (traceMap p) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact fun x => ⟨fun i => if i = 0 then x else 0, by simp [traceMap]⟩
  have nz : (fun _ : ZMod p => (1 : ZMod p)) ≠ 0 :=
    fun h => one_ne_zero (congrFun h 0)
  have d := (delta p).finrank_range_add_finrank_ker
  have e := (traceMap p).finrank_range_add_finrank_ker
  rw [kernel,finrank_span_singleton nz] at d
  rw [onto,finrank_top,finrank_self] at e
  have eq := Submodule.eq_of_le_of_finrank_eq le (by omega)
  change t ∈ LinearMap.range (delta p) ↔ t ∈ LinearMap.ker (traceMap p)
  rw [eq]

/-- Arithmetic Frobenius convention. The local Hilbert 90 equation is
t_i = z_i - z_{i+1}. The character of the norm is the sum of the z_i. -/
theorem invariant (z t : ZMod p → ZMod p) (h : delta p z = t) :
    ∑ i, z i = moment t := by
  subst t
  have e : (∑ i, i * z (i+1)) = ∑ j, (j-1)*z j := by
    simpa using Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun j => (j-1)*z j)
  change ∑ i, z i = ∑ i, i*(z i-z (i+1))
  simp only [mul_sub,Finset.sum_sub_distrib,e]
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,sub_sub_cancel]

theorem rotate (t : ZMod p → ZMod p) (h : ∑ i, t i = 0) (a : ZMod p) :
    moment (fun i => t (i+a)) = moment t := by
  have e := Equiv.sum_comp (Equiv.addRight a) (fun j => (j-a)*t j)
  simpa [moment,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h] using e

theorem scalar_wall (odd : (2 : ZMod p) ≠ 0) (a : ZMod p) :
    moment (fun _ => a) = 0 := by
  have e : (∑ i : ZMod p, -i) = ∑ i : ZMod p, i :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) id
  rw [Finset.sum_neg_distrib] at e
  have g : (2 : ZMod p) * (∑ i : ZMod p, i) = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp e
  rw [moment,← Finset.sum_mul,(mul_eq_zero.mp g).resolve_left odd,zero_mul]

theorem prescribe (a : ZMod p) :
    ∃ t : ZMod p → ZMod p, (∑ i, t i) = 0 ∧ moment t = a := by
  let z : ZMod p → ZMod p := fun i => if i = 0 then a else 0
  refine ⟨delta p z,(exactness _).mp ⟨z,rfl⟩,?_⟩
  rw [← invariant z _ rfl]
  simp [z]

theorem add (s t : ZMod p → ZMod p) :
    moment (s+t) = moment s + moment t := by
  simp [moment,mul_add,Finset.sum_add_distrib]

theorem several {I : Type} [Fintype I] (t : I → ZMod p → ZMod p) :
    moment (∑ i, t i) = ∑ i, moment (t i) := by
  simp only [moment,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem quadratic_residues :
    13^8 % 17 = 1 ∧ 17^6 % 13 = 1 ∧ 13^2 % 5 = 4 ∧ 17^2 % 5 = 4 ∧
    5^8 % 17 = 16 ∧ 5^4 = 625 ∧ (5:ℕ)^2 = 25 := by decide

theorem cubic_residues :
    181^2 % 7 = 1 ∧ 7^60 % 181 = 1 ∧ 433 % 7 = 6 ∧ 433^60 % 181 = 1 ∧
    37^2 % 181 = 102 ∧ 100^2 % 181 = 45 ∧ 43^2 % 181 = 39 ∧
    (37^3+37^2) % 181 = 75 ∧ (100^3+100^2) % 181 = (201:ℕ) % 181 ∧
    (43^3+43^2) % 181 = 87 ∧ 2^90 % 181 ≠ 1 ∧ 2^60 % 181 ≠ 1 ∧
    2^36 % 181 ≠ 1 ∧ 2^88 % 181 = 45 ∧ 2^170 % 181 = 108 ∧ 2^51 % 181 = 51 ∧
    (8:ℤ)^3-8^2-2*8+1 = 433 ∧ (2^3+2^2-2*2-1:ℤ)^3 = 343 := by decide

theorem witnesses :
    moment (fun _ : ZMod 2 => 1) = 1 ∧
    moment (fun i : ZMod 3 => if i = 0 then 2 else if i = 1 then 1 else 0) = 1 ∧
    moment (fun _ : ZMod 3 => 1) = 0 := by
  refine ⟨?_,?_,scalar_wall (by decide) _⟩
  · rw [← invariant (fun i => i) _ (by funext i; revert i; decide)]
    decide
  · rw [← invariant (fun i => if i = 1 then 1 else 0) _ (by funext i; revert i; decide)]
    simp

end Residues

end BrauerManinLifting
