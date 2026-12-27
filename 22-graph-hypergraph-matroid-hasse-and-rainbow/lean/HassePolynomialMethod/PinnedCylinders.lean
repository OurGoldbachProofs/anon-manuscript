import HassePolynomialMethod.RestrictedFibers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

def charge (d : I → ℕ) (i : I) (x : Bool) := if x then d i else 0

def signBit (K : Type*) [Field K] (x : Bool) : K := if x then 1 else -1

def accepts (U V : Finset I) (i : I) (x : Bool) :=
  (i ∈ U → x = true) ∧ (i ∈ V → x = false)

def Fits (U V : Finset I) (x : I → Bool) :=
  ∀ i, accepts U V i (x i)

def freeMass (d : I → ℕ) (U V : Finset I) :=
  ∑ i with i ∉ U ∪ V, d i

def layer (d : I → ℕ) (q b : ℕ) : Finset (I → Bool) :=
  univ.filter fun x => (∑ i, charge d i (x i)) % q = b

def spin (K : Type*) [Field K] (x : I → Bool) : K :=
  ∏ i, signBit K (x i)

open scoped Classical in
def pinWeight (K : Type*) [Field K] (U V : Finset I) (i : I) (x : Bool) : K :=
  if accepts U V i x then signBit K x else 0

omit [DecidableEq I] in
open scoped Classical in
theorem pin_eval (U V : Finset I) (x : I → Bool) :
    (∏ i, pinWeight K U V i (x i)) = if Fits U V x then spin K x else 0 := by
  by_cases hx : Fits U V x
  · rw [ite_eq_left hx]
    exact prod_congr rfl fun i _ => ite_eq_left (hx i)
  · rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

omit [Fintype I] in
theorem pin_column {U V : Finset I} (h : Disjoint U V)
    (d : I → ℕ) (i : I) :
    column (A := fun _ => Bool) (pinWeight K U V) (charge d) i =
      (if i ∈ U then X ^ d i else 1) * (if i ∈ V then -1 else 1) *
      (if i ∉ U ∪ V then X ^ d i - 1 else 1) := by
  classical
  have hv : i ∈ U → i ∉ V := fun hi => Finset.disjoint_left.mp h hi
  unfold column enumerator
  rw [Fintype.sum_bool]
  by_cases hu : i ∈ U
  · simp [pinWeight,accepts,signBit,charge,hu,hv hu]
  · by_cases hw : i ∈ V <;> simp [pinWeight,accepts,signBit,charge,hu,hw,sub_eq_add_neg]

variable {p e q : ℕ} [Fact p.Prime] [CharP K p]

theorem pin_product {U V : Finset I} (h : Disjoint U V) (d : I → ℕ)
    (hd : ∀ i, ∃ a, d i = p ^ a) :
    (∏ i, column (A := fun _ => Bool) (pinWeight K U V) (charge d) i) =
      (X-1) ^ freeMass d U V * ((X ^ (∑ i ∈ U, d i)) * (-1) ^ V.card) := by
  have e' (i : I) : (X ^ d i - 1 : K[X]) = (X - 1) ^ d i := by
    obtain ⟨a,ha⟩ := hd i
    rw [ha,at_one_power]
  simp only [pin_column h,e',prod_mul_distrib,← prod_filter,filter_mem_eq_inter,
    univ_inter,prod_pow_eq_pow_sum,prod_const,freeMass]
  ring

open scoped Classical in
theorem pin_sum (hq : q = p ^ e) (d : I → ℕ) (hd : ∀ i, ∃ a, d i = p ^ a)
    (U V : Finset I) (hm : q ≤ freeMass d U V + 1) {b : ℕ} (hb : b < q) :
    (∑ x ∈ layer d q b, if Fits U V x then spin K x else 0) =
      if Disjoint U V ∧ freeMass d U V + 1 = q then (-1) ^ V.card else 0 := by
  by_cases h : Disjoint U V
  · simp_rw [← pin_eval]
    change fiber (A := fun _ => Bool) (pinWeight K U V) (charge d) q b = _
    rw [factor_fiber _ _ (Nat.zero_lt_of_lt hb),pin_product h d hd,edge_or_zero hq _ hm hb]
    simp [h]
  · rw [ite_eq_right (fun H => h H.1)]
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    intro hx
    apply h
    exact Finset.disjoint_left.mpr fun i hu hv => (by decide : true ≠ false)
      (((hx i).1 hu).symm.trans ((hx i).2 hv))
end HassePolynomialMethod
