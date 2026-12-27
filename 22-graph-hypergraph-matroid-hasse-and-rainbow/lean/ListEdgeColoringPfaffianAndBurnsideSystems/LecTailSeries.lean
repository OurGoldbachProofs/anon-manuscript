import ListEdgeColoringPfaffianAndBurnsideSystems.LecFrobenius
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Tail

variable {E R : Type} [CommRing R]

theorem order_low (Q : MvPolynomial E R) (h : MvPolynomial.constantCoeff Q = 0)
    (i : ℕ) (t : E →₀ ℕ) (ht : t.degree < i) : (Q ^ i).coeff t = 0 := by
  classical
  induction i generalizing t with
  | zero => omega
  | succ i ih =>
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have he := Finset.mem_antidiagonal.mp hu
    rw [← he, map_add] at ht
    by_cases hz : u.2 = 0
    · rw [hz, ← MvPolynomial.constantCoeff_eq,h,mul_zero]
    have hn := mt (Finsupp.degree_eq_zero_iff _).mp hz
    rw [ih u.1 (by omega),zero_mul]

theorem truncate (P : MvPolynomial E R) (a : R) (h : MvPolynomial.constantCoeff P = a)
    (t : E →₀ ℕ) {N k : ℕ} (ht : t.degree ≤ N) (hk : N ≤ k) :
    (P ^ k).coeff t =
      ∑ i ∈ Finset.range (N+1), ((P - MvPolynomial.C a) ^ i).coeff t *
        a ^ (k-i) * (k.choose i : R) := by
  let Q := P - MvPolynomial.C a
  have hz : MvPolynomial.constantCoeff Q = 0 := by simp [Q,h]
  have he : P ^ k = (Q + MvPolynomial.C a) ^ k := by simp [Q]
  rw [he, add_pow,MvPolynomial.coeff_sum]
  have heq (x : MvPolynomial E R) (j n : ℕ) :
      (x * MvPolynomial.C a ^ j * (n : MvPolynomial E R)).coeff t =
      x.coeff t * a ^ j * (n : R) := by
    rw [← map_pow,show (n : MvPolynomial E R) = MvPolynomial.C (n : R) by rw [map_natCast],
      mul_comm _ (MvPolynomial.C (n : R)), MvPolynomial.coeff_C_mul,
      mul_comm x, MvPolynomial.coeff_C_mul]
    ring
  simp only [heq]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [order_low Q hz i t (by omega),zero_mul,zero_mul]

noncomputable def interpolant (N : ℕ) (f : ℕ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (N+1), Polynomial.C (f i / (i.factorial : ℚ)) * descPochhammer ℚ i

theorem evaluate (N k : ℕ) (f : ℕ → ℚ) :
    (interpolant N f).eval (k : ℚ) =
      ∑ i ∈ Finset.range (N+1), f i * (k.choose i : ℚ) := by
  rw [interpolant, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_choose_eq_descPochhammer_div]
  ring

theorem tail_unit {P : Polynomial ℚ} (h : P ≠ 0) : ∃ a : ℕ, ∀ k : ℕ, a < k → P.eval (k : ℚ) ≠ 0 := by
  have hf := (Polynomial.finite_setOfPred_isRoot h).preimage
    (f := fun i : ℕ => (i : ℚ)) Nat.cast_injective.injOn
  obtain ⟨a,ha⟩ := hf.bddAbove
  exact ⟨a, fun k hk he => hk.not_ge (ha (show (k : ℚ) ∈ {x | P.IsRoot x} from he))⟩

end Tail

end Lec
