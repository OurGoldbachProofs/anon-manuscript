import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Tactic.Linarith

namespace GraphMatroidExt
open Finset MvPolynomial

variable {K I T : Type*} [Field K] [Fintype I] [Fintype T]

noncomputable def jetForm (m : I → ℕ) (lift : I → MvPolynomial I K)
    (c : T → K) (d : T → I → ℕ) : MvPolynomial I K :=
  ∑ t, C (c t) * ∏ i, X i ^ (d t i / m i) * lift i ^ (d t i % m i)

def sumTerms (c : T → K) (d : T → I → ℕ) (x : I → K) :=
  ∑ t, c t * ∏ i, x i ^ d t i

theorem jetValue (m : I → ℕ) (lift : I → MvPolynomial I K)
    (c : T → K) (d : T → I → ℕ) (x : I → K)
    (hv : ∀ i, eval (fun j => x j ^ m j) (lift i) = x i) :
    eval (fun j => x j ^ m j) (jetForm m lift c d) = sumTerms c d x := by
  simp only [jetForm, sumTerms, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X, hv,
    ← pow_mul, ← pow_add, Nat.div_add_mod]

theorem gridTest (L : I → Finset K) (m : I → ℕ) (lift : I → MvPolynomial I K)
    (c : T → K) (d : T → I → ℕ)
    (hv : ∀ x : I → K, (∀ i, x i ∈ L i) → ∀ i, eval (fun j => x j ^ m j) (lift i) = x i)
    (hi : ∀ i, Function.Injective (fun x : K => x ^ m i))
    (hd : ∀ i, degreeOf i (jetForm m lift c d) < (L i).card) :
    (∃ x : I → K, (∀ i, x i ∈ L i) ∧ sumTerms c d x ≠ 0) ↔
      ∃ a, (jetForm m lift c d).coeff a ≠ 0 := by
  classical
  have hz : jetForm m lift c d = 0 ↔
      ∀ x : I → K, (∀ i, x i ∈ L i) → sumTerms c d x = 0 := by
    constructor
    · intro h x hx
      rw [← jetValue m lift c d x (hv x hx), h, map_zero]
    · intro h
      apply eq_zero_of_eval_zero_at_prod_finset _ (fun i => (L i).image (fun x => x ^ m i))
      · intro i
        rw [card_image_of_injective _ (hi i)]
        exact hd i
      · intro y hy
        choose x hx he using (fun i => mem_image.mp (hy i))
        rw [← funext he, jetValue m lift c d x (hv x hx)]
        exact h x hx
  contrapose!
  simp only [← hz]
  exact ⟨fun h => by rw [h]; simp, fun h => MvPolynomial.ext _ _ fun a => by rw [h]; rfl⟩

theorem jetBudget (m r : I → ℕ) (lift : I → MvPolynomial I K)
    (c : T → K) (d : T → I → ℕ)
    (hl : ∀ i, degreeOf i (lift i) ≤ r i)
    (hn : ∀ i j, i ≠ j → degreeOf i (lift j) = 0)
    (N : I → ℕ) (hp : ∀ i, 0 < N i)
    (hb : ∀ t i, d t i / m i + d t i % m i * r i < N i) :
    ∀ i, degreeOf i (jetForm m lift c d) < N i := by
  classical
  intro i
  unfold jetForm
  refine lt_of_le_of_lt (degreeOf_sum_le _ _ _) ?_
  apply (Finset.sup_lt_iff (hp i)).mpr
  intro t _
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_C, zero_add]
  refine lt_of_le_of_lt (degreeOf_prod_le _ _ _) ?_
  rw [sum_eq_single i]
  · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
    refine lt_of_le_of_lt (add_le_add (degreeOf_pow_le _ _ _) (degreeOf_pow_le _ _ _)) ?_
    simp only [degreeOf_X, ↓reduceIte, mul_one]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hl i)) _) (hb t i)
  · intro j _ hj
    refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
    refine (add_le_add (degreeOf_pow_le _ _ _) (degreeOf_pow_le _ _ _)).trans ?_
    rw [degreeOf_X_of_ne (Ne.symm hj), hn i j (Ne.symm hj)]
    simp
  · simp

theorem sharpBudget {m r n : ℕ} (hm : 1 < m) (hr : 0 < r)
    (hd : n + 1 < m*r + m) : n / m + n % m * r < m*r := by
  have mp : 0 < m := by omega
  have hu : n / m < r + 1 := (Nat.div_lt_iff_lt_mul mp).mpr (by nlinarith)
  have h := Nat.div_add_mod n m
  have hb := Nat.mod_lt n mp
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with ha | ha
  · nlinarith [Nat.mul_le_mul_right r (show n % m + 1 ≤ m by omega)]
  · rw [ha] at h ⊢
    nlinarith [Nat.mul_le_mul_right r (show n % m + 2 ≤ m by omega)]

theorem heterogeneous [Fintype K] (m r : I → ℕ)
    (hq : ∀ i, m i * r i = Fintype.card K) (hm : ∀ i, 1 < m i)
    (c : T → K) (d : T → I → ℕ)
    (hd : ∀ t i, d t i + 1 < Fintype.card K + m i) :
    (∃ x, sumTerms c d x ≠ 0) ↔
      ∃ a, (jetForm m (fun i => X i ^ r i) c d).coeff a ≠ 0 := by
  classical
  have inv (i : I) (x : K) : (x ^ m i) ^ r i = x := by
    rw [← pow_mul, hq, FiniteField.pow_card]
  have hp (i : I) : 0 < r i := Nat.pos_of_ne_zero (fun he => by
    have h := hq i
    rw [he, mul_zero] at h
    exact Fintype.card_ne_zero h.symm)
  have he := gridTest (fun _ => univ) m (fun i => X i ^ r i) c d
    (fun x _ i => by rw [map_pow, eval_X, inv])
    (fun i => Function.LeftInverse.injective (g := fun x => x ^ r i) (inv i))
    (jetBudget m r _ _ _ (fun i => (degreeOf_pow_le _ _ _).trans (by simp))
      (fun i j h => Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans
        (by simp [degreeOf_X_of_ne h]))) _ (fun _ => by rw [card_univ]; exact Fintype.card_pos)
      (fun t i => by
        rw [card_univ, ← hq i]
        exact sharpBudget (hm i) (hp i) (by rw [hq i]; exact hd t i)))
  simpa using he

end GraphMatroidExt
