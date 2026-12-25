import AlgebraicLifting.Core.F64Rigidity
import AlgebraicLifting.Core.Torus

/-! The cubic power substitution has budget six per row, for both systems. -/

noncomputable section
namespace AlgebraicLifting.Core.F64
open scoped Classical

def cubic (j k : Fin 2) := if j = k then 3 else 0

def leading (i j : Fin 2) := if i = j then 1 else 0

def exponent (i : Fin 2) (u : Tail) (j : Fin 2) := if i = j then tailX u else tailY u

def folded (i : Fin 2) (u : Tail) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => 3 * exponent i u j % 63

def correction (changed : Bool) (i : Fin 2) (u : Tail) : K :=
  if changed ∧ i = 0 ∧ u.1 = 0 then g else 0

theorem correction_eval (changed : Bool) (x : Point) :
    (∑ u : Tail, correction changed 0 u * characterValue (exponent 0 u) x) =
    MvPolynomial.eval (fun i => (x i : K))
      (if changed then MvPolynomial.C g * selector 0 * selector 1 else 0) := by
  cases changed
  · simp [correction]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three, ite_eq_left rfl, map_mul, map_mul,
    MvPolynomial.eval_C]
  simp [correction, characterValue, exponent, Fin.prod_univ_two, tailX, tailY,
    selector, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem row_character (i : Fin 2) (x : Point) :
    1 * characterValue (leading i) x +
    ∑ u : Tail, tailValue u * characterValue (exponent i u) x =
    row (x i) (x (1-i)) := by
  fin_cases i <;> simp [characterValue, leading, exponent, Fin.prod_univ_two, row]
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem solution_character (changed : Bool) (x : Solutions changed) (i : Fin 2) :
    1 * characterValue (leading i) x.val +
    ∑ u : Tail, (tailValue u + correction changed i u) * characterValue (exponent i u) x.val = 0 := by
  simp only [add_mul, Finset.sum_add_distrib, ← add_assoc, row_character]
  have h := x.property
  rw [test, first, map_add, poly_eval, poly_eval] at h
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [correction_eval]
    exact h.1
  · simpa [correction] using h.2

theorem tail_even (i : Fin 2) (u : Tail) (j : Fin 2) : (folded i u j : K) = 0 := by
  rw [CharP.cast_eq_zero_iff K 2]
  simp only [folded, Finsupp.equivFunOnFinite_symm_apply_apply, exponent]
  have h := pullback_support u
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  split <;> grind

theorem tail_weight (i : Fin 2) (u : Tail) : Finsupp.weight (fun _ => 1 : Fin 2 → ℕ) (folded i u) ≤ 6 := by
  have h := pullback_support u
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> simp [folded, exponent] <;> grind

theorem leading_det : (Matrix.of fun i j : Fin 2 =>
    ((Finsupp.single i 3 : Fin 2 →₀ ℕ) j : K)).det ≠ 0 := by
  simp [Matrix.det_fin_two, Finsupp.single_apply]
  have : (3 : K) = 1 := by
    have h := CharP.cast_eq_mod K 2 3
    norm_num at h
    exact h
  simp [this]

theorem modular_bound (changed : Bool) :
    TranslateBounds (fun x : Solutions changed => x.val) (pullPower cubic) 36 := by
  have h : (∏ _ : Fin 2, 6 : ℕ) = 36 := by simp
  rw [← h]
  refine modularTorusBound leading exponent (fun _ => 1)
    (fun i u => tailValue u + correction changed i u) (fun _ => one_ne_zero) cubic
    (fun _ _ => 0) (fun i => Finsupp.single i 3) folded ?_ ?_ leading_det tail_even
    (fun _ => 1) (fun _ => 6) (fun _ => Nat.one_pos) ?_ tail_weight _
    Subtype.val_injective (solution_character changed)
  · intro i k
    simp only [cubic, leading, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, zero_add, Finsupp.single_apply]
    split <;> simp [Nat.ModEq]
  · intro i u k
    simp only [cubic, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      zero_add, folded, Finsupp.equivFunOnFinite_symm_apply_apply, card, Nat.ModEq, Nat.mod_mod]
  · intro i
    simp [Finsupp.weight_single]

theorem attained (z : Point) :
    hits (fun x : Solutions false => x.val) (pullPower cubic) z = 36 :=
  (modular_bound false).rigid exact_count z

end AlgebraicLifting.Core.F64
