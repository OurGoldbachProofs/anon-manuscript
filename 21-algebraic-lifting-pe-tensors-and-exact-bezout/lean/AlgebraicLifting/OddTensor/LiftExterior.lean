import Mathlib

/-! # Even row selections depend only on the second exterior power

This determinant comparison works over commutative rings, including dual
numbers. No division by a factorial, rank decomposition, or genericity
assumption is needed.
-/

noncomputable section
namespace AlgebraicLifting.OddTensor.Lift

open Matrix Finset

variable {ι R : Type} [CommRing R]

def minor (H : Matrix ι ι R) (i j k l : ι) : R :=
  H i k * H j l - H i l * H j k

variable [DecidableEq ι] [Fintype ι]

theorem det_pair (h₂ : IsUnit (2 : R)) {B C : Matrix ι ι R} {i j : ι} (hij : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → B k = C k)
    (h : ∀ a b, minor B i j a b = minor C i j a b) : B.det = C.det := by
  let τ := Equiv.swap i j
  have twice (A : Matrix ι ι R) : 2 * A.det = A.det - (A.submatrix τ id).det := by
    rw [det_permute, Equiv.Perm.sign_swap hij]
    simp [two_mul]
  apply h₂.mul_left_cancel
  rw [twice B, twice C]
  rw [← det_transpose B, ← det_transpose (B.submatrix τ id), ← det_transpose C,
    ← det_transpose (C.submatrix τ id)]
  simp only [det_apply', transpose_apply, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  let s := (univ.erase i).erase j
  have aux (A : Matrix ι ι R) :
      (∏ k, A k (σ k)) - (∏ k, A (τ k) (σ k)) =
        minor A i j (σ i) (σ j) * ∏ k ∈ s, A k (σ k) := by
    have hp (f : ι → R) : (∏ k, f k) = (∏ k ∈ s, f k) * f j * f i := by
      unfold s
      rw [prod_erase_mul _ _ (by simp [hij.symm]), prod_erase_mul _ _ (mem_univ _)]
    rw [hp, hp]
    have he : (∏ k ∈ s, A (τ k) (σ k)) = ∏ k ∈ s, A k (σ k) := by
      refine prod_congr rfl fun k hk => ?_
      have hh := (mem_erase.mp hk)
      rw [show τ k = k from Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hh.2).1 hh.1]
    rw [he]
    simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, minor]
    ring
  exact (aux B).trans (Eq.trans (congrArg₂ (· * ·) (h _ _) (prod_congr rfl (fun k hk => by
    have hh := mem_erase.mp hk
    exact congrFun (same k (mem_erase.mp hh.2).1 hh.1) _))) (aux C).symm)

def select (s : Finset ι) (B A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of (s.piecewise B A)

theorem select_det (h₂ : IsUnit (2 : R)) {B C : Matrix ι ι R}
    (h : ∀ i j a b, minor B i j a b = minor C i j a b)
    (s : Finset ι) (he : Even s.card) (A : Matrix ι ι R) :
    (select s B A).det = (select s C A).det := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with hs | hs
    · subst s
      congr 1
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < s.card by
      have := hs.card_pos
      rw [Nat.even_iff] at he
      omega)
    let t := (s.erase i).erase j
    have hji : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
    have sub : t ⊂ s := (erase_subset j _).trans_ssubset (erase_ssubset hi)
    have ht : Even t.card := by
      rw [Nat.even_iff] at he ⊢
      rw [show t.card = s.card - 1 - 1 by
        rw [show t = (s.erase i).erase j from rfl, card_erase_of_mem hji, card_erase_of_mem hi]]
      omega
    let D := select t C (select s B A)
    have hb : select t B (select s B A) = select s B A := by
      ext k l
      by_cases hk : k ∈ t
      · simp [select, piecewise, hk, sub.1 hk]
      · simp [select, piecewise, hk]
    have hx : (select s B A).det = D.det := by
      simpa only [hb] using ih t sub ht (select s B A)
    apply hx.trans
    apply det_pair h₂ hij
    · intro k hki hkj
      funext l
      by_cases hk : k ∈ s <;> simp [D, select, piecewise, t, hki, hkj, hk]
    · intro a b
      simpa [minor, D, select, piecewise, t, hi, hj] using h i j a b

theorem det_sum_select (A B : Matrix ι ι R) :
    (B + A).det = ∑ s : Finset ι, (select s B A).det :=
  detRowAlternating.map_add_univ B A

theorem select_neg (s : Finset ι) (B A : Matrix ι ι R) :
    (select s (-B) A).det = (-1) ^ s.card * (select s B A).det := by
  let c := fun i => if i ∈ s then (-1 : R) else 1
  have he : select s (-B) A = Matrix.of (fun i j => c i * select s B A i j) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [select, piecewise, c, hi]
  rw [he, det_mul_column c (select s B A)]
  simp [c]

theorem det_even_part (h₂ : IsUnit (2 : R)) {B C : Matrix ι ι R}
    (h : ∀ i j a b, minor B i j a b = minor C i j a b) (A : Matrix ι ι R) :
    (B + A).det + (-B + A).det = (C + A).det + (-C + A).det := by
  simp only [det_sum_select, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [select_neg, select_neg]
  rcases Nat.even_or_odd s.card with he | ho
  · rw [select_det h₂ h s he A]
  · rw [ho.neg_one_pow]
    simp

end AlgebraicLifting.OddTensor.Lift
