import AlgebraicLifting.OddTensor.Bridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.OddTensor

open Matrix
variable {K A B : Type} [Field K] {d p : ℕ}

theorem twoColumns [Fintype B] (M : Matrix A B K) (u v : A → K) (f g : B → K)
    (h : ∀ i j, M i j = u i * f j + v i * g j) : M.rank ≤ 2 := by
  let L : Matrix A (Fin 2) K := Matrix.of fun i k => ![u i, v i] k
  let R : Matrix (Fin 2) B K := Matrix.of fun k j => ![f j, g j] k
  have eq : M = L * R := by
    ext i j
    rw [h]
    simp [L, R, Matrix.mul_apply, Fin.sum_univ_two]
  rw [eq]
  exact (rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width)

def average (t : A → K) (a : Fin d → A) := (d : K)⁻¹ * ∑ j, t (a j)

theorem averageSymm (t : A → K) (a : Fin d → A) (u : Equiv.Perm (Fin d)) :
    average t (a ∘ u) = average t a := by
  unfold average
  rw [← Equiv.sum_comp u (fun j => t (a j))]
  rfl

theorem averageLinear (t w : A → K) (z : K) (a : Fin d → A) :
    average (t + z • w) a = average t a + z * average w a := by
  simp only [average, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem averageDiag (h : (d : K) ≠ 0) (t : A → K) (i : A) :
    average t (fun _ : Fin d => i) = t i := by
  simp [average, nsmul_eq_mul, h]

theorem averageRank [Fintype A] (t : A → K) :
    (flat (d := d) (average t)).rank ≤ 2 := by
  let z := ((↑(d+1) : K))⁻¹
  refine twoColumns _ t (fun _ => 1) (fun _ => z)
    (fun b => z * ∑ j, t (b j)) ?_
  intro i b
  simp only [flat, of_apply, average, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, z]
  ring

def herm (α : K) (q : ℕ) (t : A → K) : Matrix A A K :=
  Matrix.of fun i j => α * t j + α ^ q * t i

theorem hermitianRank [Fintype A] (α : K) (q : ℕ) (t : A → K) :
    (herm α q t).rank ≤ 2 := by
  refine twoColumns _ (fun _ => α) t t (fun _ => α ^ q) ?_
  intro i j
  simp [herm, mul_comm (α ^ q)]

theorem hermitianDiag {α : K} {q : ℕ} (h : α + α ^ q = 1) (t : A → K) (i : A) :
    herm α q t i i = t i := by
  simp [herm, ← add_mul, h]

theorem hermitianStar [Fact p.Prime] [CharP K p] {α : K} {e : ℕ}
    (h : α + α ^ (p ^ e) = 1) (t : A → K) (ht : ∀ i, t i ^ (p ^ e) = t i)
    (i j : A) : herm α (p ^ e) t i j ^ (p ^ e) = herm α (p ^ e) t j i := by
  have hh := congrArg (fun z : K => z ^ (p ^ e)) h
  simp only [add_pow_char_pow, one_pow] at hh
  have he := add_left_cancel (hh.trans ((add_comm _ _).trans h).symm)
  simp only [herm, of_apply, add_pow_char_pow, mul_pow, ht, he, add_comm]

open Polynomial

theorem tangent [Fintype A] [CharP K p] (hd : p ∣ d)
    (T : (Fin d → A) → K[X]) (v : A → K[X]) (t dt : A → K)
    (h : evalDiag T v = ∑ i, (C (t i) + X * C (dt i)) * v i ^ d) :
    eval 0 (derivative (evalDiag T v)) = ∑ i, dt i * (eval 0 (v i)) ^ d := by
  have hz := (CharP.cast_eq_zero_iff K p d).mpr hd
  rw [h, derivative_sum, eval_finsetSum]
  simp [derivative_pow, hz]

theorem moving [Fintype A] [Fact p.Prime] [CharP K p] {e : ℕ} [NeZero d]
    (hd : d = p ^ (e+1)) (T : (Fin d → A) → K[X])
    (hc : ∀ a, T (shift a) = T a) (t dt z dz : A → K)
    (ht : ∀ i, T (fun _ => i) = C (t i) + X * C (dt i)) :
    eval 0 (derivative (evalDiag T (fun i => C (z i) + X * C (dz i)))) =
      ∑ i, dt i * z i ^ d := by
  have hs : p ∣ d := hd.symm ▸ dvd_pow_self p (Nat.succ_ne_zero e)
  have h := tangent hs T (fun i => C (z i) + X * C (dz i)) t dt
    (by rw [cyclicPowerDiag hd T hc]; simp only [ht])
  simpa using h

end AlgebraicLifting.OddTensor
