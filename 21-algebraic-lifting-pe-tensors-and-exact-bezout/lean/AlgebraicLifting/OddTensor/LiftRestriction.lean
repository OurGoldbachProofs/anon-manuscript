import AlgebraicLifting.OddTensor.LiftBasics

/-! # Alternating restrictions by second differences -/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

def skip (i : Fin n) : Fin (n+2) := i.succ.succ

def perturb {R : Type} [CommRing R] (M : Square (n+2) R) (x : R) :
    Square (n+2) R := M + single 1 0 (-x) + single 0 1 x

theorem perturb_det {R : Type} [CommRing R] (M : Square (n+2) R) (x : R) :
    (perturb M x).det = M.det + x *
      ((M.submatrix (1 : Fin (n+2)).succAbove Fin.succ).det -
       (M.submatrix Fin.succ (1 : Fin (n+2)).succAbove).det) +
      x ^ 2 * (M.submatrix skip skip).det := by
  let r := (1 : Fin (n+2)).succAbove
  have h₀ : r 0 = 0 := rfl
  have he (j : Fin (n+1)) : 0 = r j ↔ 0 = j := by
    rw [← h₀]
    exact Fin.succAbove_right_injective.eq_iff
  have e : (M + single 1 0 (-x)).submatrix Fin.succ r =
      M.submatrix Fin.succ r + single 0 0 (-x) := by
    ext i j
    simp only [Matrix.add_apply, submatrix_apply, Matrix.single_apply, he]
    simp only [show (1 : Fin (n+2)) = Fin.succ 0 from rfl, Fin.succ_inj]
  have hrr : r ∘ Fin.succ = skip := by
    funext i
    exact (Fin.succ_succAbove_succ 0 i).trans (congrArg Fin.succ (Fin.zero_succAbove i))
  rw [perturb, det_add_entry, det_add_entry, Fin.succAbove_zero, e, det_add_entry,
    Fin.succAbove_zero, submatrix_submatrix, hrr]
  change M.det + (-1) ^ (1 + 0 : ℕ) * -x * _ + (-1) ^ (0 + 1 : ℕ) * x *
    ((M.submatrix Fin.succ r).det + (-1) ^ (0 + 0 : ℕ) * -x * (M.submatrix skip skip).det) = _
  unfold r
  ring

theorem alternating_perturb {A : Square (n+2) (ZMod p)} (hA : Alternating A)
    (x : ZMod p) : Alternating (perturb A x) := by
  intro i j
  simp only [perturb, Matrix.add_apply, Matrix.single_apply, hA i j, and_comm]
  split_ifs <;> ring

theorem universal_skip (hp : 3 ≤ p) [NeZero n] {L : Square (n+2) (ZMod p)[X]}
    (h : Universal Alternating L) : Universal Alternating (L.submatrix skip skip) := by
  intro A ha
  obtain ⟨f, hf⟩ := (show Function.Injective (@skip n) by
    intro i j h'
    simpa [skip] using h').hasLeftInverse
  let B := A.submatrix f f
  have hb : Alternating B := fun i j => ha (f i) (f j)
  let M := B.map C + L
  have hm : M.submatrix skip skip = A.map C + L.submatrix skip skip := by
    ext i j
    simp [M, B, hf i, hf j]
  have hz (x : ZMod p) : derivative (perturb M (C x)).det = 0 := by
    have eq : perturb M (C x) = (perturb B x).map C + L := by
      ext i j
      simp [perturb, M, Matrix.single_apply, apply_ite C, add_right_comm]
    rw [eq]
    exact h _ (alternating_perturb hb x)
  have eq : (perturb M (C 1)).det + (perturb M (C (-1))).det - (M.det + M.det) =
      (M.submatrix skip skip).det + (M.submatrix skip skip).det := by
    rw [perturb_det, perturb_det, map_neg, map_one]
    ring
  have e := congrArg derivative eq
  have h₀ : derivative M.det = 0 := h B hb
  rw [derivative_sub, derivative_add, derivative_add, hz, hz, h₀, zero_add, sub_zero,
    derivative_add, ← two_mul, hm] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (two_ne hp)

theorem alternating_permute {L : Square n (ZMod p)[X]} (h : Universal Alternating L)
    (e : Equiv.Perm (Fin n)) : Universal Alternating (L.submatrix e e) := by
  intro A hA
  have hb : Alternating (A.submatrix e.symm e.symm) := fun i j => hA _ _
  have he := h _ hb
  rw [← det_submatrix_equiv_self e] at he
  have eq : ((A.submatrix e.symm e.symm).map C + L).submatrix e e =
      A.map C + L.submatrix e e := by ext i j; simp
  rw [eq] at he
  exact he

theorem alternating_restrict {m : ℕ} [NeZero m] (hp : 3 ≤ p)
    {L : Square n (ZMod p)[X]} (h : Universal Alternating L)
    (f : Fin m → Fin n) (hf : Function.Injective f) (hn : n % 2 = m % 2) :
    Universal Alternating (L.submatrix f f) := by
  have hm : m ≤ n := by simpa using Fintype.card_le_of_injective _ hf
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 * k := ⟨(n - m) / 2, by omega⟩
  clear hm hn
  induction k with
  | zero => exact alternating_permute h (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf))
  | succ k ih =>
    let g : Fin m → Fin (m + 2 * k) := Fin.castLE (by omega)
    have hg : Function.Injective g := Fin.castLE_injective _
    have hh : Function.Injective (skip ∘ g) := by
      intro x y e
      apply hg
      simpa [skip] using e
    obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (skip ∘ g) f hh hf
    have h' := ih (universal_skip hp (alternating_permute h e)) g hg
    rw [submatrix_submatrix, submatrix_submatrix, show e ∘ skip ∘ g = f from funext he] at h'
    exact h'

end AlgebraicLifting.OddTensor.Lift
