import PowerReciprocityV3.OddCircuit
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace OddHilbert
open Finset

variable {p q b : ℕ}

theorem table_nat (n : ℕ) (f : ℕ → ℕ) : (table n f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp [table, List.range_succ]

theorem packAux_eq (n : ℕ) (x : VectorQ) :
    packAux q b n x = ∑ j ∈ range n, (atCoeff x j % q) * b^j := by
  induction n generalizing x with
  | zero => simp [packAux]
  | succ n ih =>
    cases x with
    | nil => simp [atCoeff, packAux]
    | cons a x =>
      rw [packAux, ih, mul_sum, sum_range_succ']
      conv_rhs => rw [add_comm]
      simp only [atCoeff, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, pow_zero, mul_one]
      refine congrArg (_ + ·) (sum_congr rfl ?_)
      intro j _
      rw [pow_succ]
      ring

def cyclic (p q : ℕ) (x y : VectorQ) (i : ℕ) :=
  ∑ j ∈ range p, (atCoeff x j % q) * (atCoeff y ((i+p-j)%p) % q)

theorem cyclic_le (hq : 0 < q) (x y : VectorQ) (i : ℕ) :
    cyclic p q x y i + 2 ≤ radix p q := by
  refine Nat.add_le_add_right ?_ _
  calc
    _ ≤ ∑ _j ∈ range p, q*q := sum_le_sum fun _ _ =>
      Nat.mul_le_mul (Nat.mod_lt _ hq).le (Nat.mod_lt _ hq).le
    _ = p*(q*q) := by simp

theorem below_wrap (hb : 0 < b) (f : ℕ → ℕ) (h : ∀ i, f i + 2 ≤ b)
    (n : ℕ) : (∑ i ∈ range n, f i * b^i) + (if n=0 then 0 else 1) < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ, ite_eq_right (Nat.succ_ne_zero n)]
    have ht := Nat.mul_le_mul_left (b^n) (h n)
    rw [Nat.mul_add, Nat.mul_comm (b^n) (f n)] at ht
    have hp : 0 < b^n := pow_pos hb _
    omega

theorem unpack (f : ℕ → ℕ) (h : ∀ i, f i < b) {n i : ℕ} (hi : i < n) :
    (∑ j ∈ range n, f j * b^j) / b^i % b = f i := by
  have hb : 0 < b := Nat.zero_lt_of_lt (h 0)
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ', add_comm, pow_zero, mul_one]
    have he : (∑ j ∈ range n, f (j+1) * b^(j+1)) =
        b * ∑ j ∈ range n, f (j+1) * b^j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [he]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (h 0), zero_add]
      exact ih (fun j => f (j+1)) (fun j => h (j+1)) (by omega : i<n)

theorem rotate (hb : 0 < b) {j : ℕ} (hj : j < p) (u : ℕ) (v : ℕ → ℕ) :
    (∑ i ∈ range p, u * v ((i+p-j)%p) * b^i) ≡
      (u*b^j)*(∑ k ∈ range p, v k * b^k) [MOD b^p-1] := by
  have hp : 0 < p := Nat.zero_lt_of_lt hj
  have h0 : b^p ≡ 1 [MOD b^p-1] :=
    ((Nat.modEq_iff_dvd' (show 1 ≤ b^p from pow_pos hb _)).mpr dvd_rfl).symm
  have he : (∑ i ∈ range p, u * v ((i+p-j)%p) * b^i) =
      ∑ k ∈ range p, u * v k * b^((k+j)%p) := by
    refine sum_bij' (fun i _ => (i+p-j)%p) (fun i _ => (i+j)%p)
      (fun i _ => mem_range.mpr (Nat.mod_lt _ hp)) (fun i _ => mem_range.mpr (Nat.mod_lt _ hp))
      ?_ ?_ ?_
    · intro i hi
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt (mem_range.mp hi)]
    · intro i hi
      have hi' := mem_range.mp hi
      by_cases hq : i+j < p
      · rw [Nat.mod_eq_of_lt hq, show i+j+p-j=i+p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi']
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+j), Nat.mod_eq_of_lt (by omega : i+j-p < p),
          show i+j-p+p-j=i by omega, Nat.mod_eq_of_lt hi']
    · intro i hi
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [he, mul_sum]
  refine Nat.ModEq.sum fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [show u*b^j*(v k*b^k) = u*v k*b^(k+j) by rw [pow_add]; ring]
  apply Nat.ModEq.mul_left
  by_cases ht : k+j < p
  · rw [Nat.mod_eq_of_lt ht]
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ k+j), Nat.mod_eq_of_lt (by omega : k+j-p < p)]
  have h1 := h0.mul_left (b^(k+j-p))
  rw [← pow_add, Nat.sub_add_cancel (by omega), mul_one] at h1
  exact h1.symm

theorem packed_mul (hp : 0 < p) (hq : 0 < q) (x y : VectorQ) :
    packed p q x * packed p q y % ((radix p q)^p-1) =
      ∑ i ∈ range p, cyclic p q x y i * (radix p q)^i := by
  have hb : 0 < radix p q := by unfold radix; omega
  have ht := below_wrap hb _ (cyclic_le hq x y) p
  rw [ite_eq_right hp.ne'] at ht
  have hlt : (∑ i ∈ range p, cyclic p q x y i * (radix p q)^i) < (radix p q)^p - 1 := by
    omega
  refine Eq.trans ?_ (Nat.mod_eq_of_lt hlt)
  change packed p q x * packed p q y ≡ _ [MOD (radix p q)^p-1]
  simp only [packed, packAux_eq, cyclic, sum_mul]
  rw [sum_comm (s := range p) (t := range p)]
  exact (Nat.ModEq.sum fun j hj =>
    rotate hb (mem_range.mp hj) (atCoeff x j % q) (fun k => atCoeff y k % q)).symm

theorem convolution_eq (p q : ℕ) (x y : VectorQ) : convolution p q x y = expanded p q x y := by
  by_cases hq : q = 0
  · simp [convolution, hq]
  simp only [convolution, hq, ↓reduceIte, expanded, table]
  refine List.map_congr_left fun i hi => ?_
  have h := List.mem_range.mp hi
  have hp := Nat.zero_lt_of_lt h
  have hq' := Nat.pos_of_ne_zero hq
  rw [packed_mul hp hq', unpack _ (fun j => Nat.lt_of_succ_le (Nat.le_of_succ_le
    (cyclic_le hq' x y j))) h]
  change cyclic p q x y i % q = (table p _).sum % q
  rw [table_nat]
  exact Nat.ModEq.sum fun _ _ => (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)

#print axioms packAux_eq
#print axioms table_nat
#print axioms cyclic_le
#print axioms below_wrap
#print axioms unpack
#print axioms rotate
#print axioms packed_mul
#print axioms convolution_eq
end OddHilbert
