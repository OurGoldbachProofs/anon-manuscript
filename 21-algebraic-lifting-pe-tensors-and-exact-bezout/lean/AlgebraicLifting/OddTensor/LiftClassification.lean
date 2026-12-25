import AlgebraicLifting.OddTensor.LiftEven
import AlgebraicLifting.OddTensor.LiftForm
import AlgebraicLifting.OddTensor.LiftWitnesses

/-! # Determinant lift classification

A difference in a diagonal entry recovers the condition on any principal
submatrix. Two-dimensional restrictions then detect the skew part too.
For alternating backgrounds the imported theorems `alternating_even_iff`,
`alternating_odd_iff` and `alternating_odd_exterior` apply.
-/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

/-- Restriction to a coordinate hyperplane by differencing the diagonal. -/
theorem symmetric_restrict [NeZero n] {L : Square (n+1) (ZMod p)[X]}
    (h : Universal Matrix.IsSymm L) (i : Fin (n+1)) :
    Universal Matrix.IsSymm (L.submatrix i.succAbove i.succAbove) := by
  intro A ha
  obtain ⟨f, hf⟩ := (Fin.succAbove_right_injective (p := i)).hasLeftInverse
  let B := A.submatrix f f
  have hb : B.IsSymm := ha.submatrix f
  have hi : (single i i (1 : ZMod p)).IsSymm := by
    apply Matrix.IsSymm.ext
    intro j k
    simp only [Matrix.single_apply, and_comm]
  have h1 := h (B + single i i 1) (hb.add hi)
  have eq : (B + single i i 1).map C + L = B.map C + L + single i i 1 := by
    ext a b
    simp [Matrix.single_apply, apply_ite C, add_right_comm]
  have eq' : (B.map C + L).submatrix i.succAbove i.succAbove =
      A.map C + L.submatrix i.succAbove i.succAbove := by
    ext a b
    simp [B, hf a, hf b]
  rw [eq, det_add_entry, eq', ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, one_mul,
    derivative_add, h B hb, zero_add] at h1
  exact h1

theorem symmetric_one {L : Square 1 (ZMod p)[X]} (h : Universal Matrix.IsSymm L) :
    Stationary L := by
  intro i j
  fin_cases i
  fin_cases j
  simpa [det_fin_one] using h 0 (by rfl)

theorem symmetric_two (hp : 3 ≤ p) {L : Square 2 (ZMod p)[X]}
    (h : Universal Matrix.IsSymm L) : Stationary L := by
  have h₀ : derivative (L 0 0) = 0 :=
    symmetric_one (symmetric_restrict h 1) 0 0
  have h₁ : derivative (L 1 1) = 0 :=
    symmetric_one (symmetric_restrict h 0) 0 0
  let a := L 0 1
  let b := L 1 0
  have h₂ : derivative a * b + a * derivative b = 0 := by
    apply neg_eq_zero.mp
    simpa [a, b, det_fin_two, h₀, h₁] using h 0 (by rfl)
  have h₃ : derivative a * (1 + b) + (1 + a) * derivative b = 0 := by
    apply neg_eq_zero.mp
    simpa [a, b, det_fin_two, h₀, h₁] using
      h (Matrix.of fun _ _ => 1) (by rfl)
  have hab : derivative a + derivative b = 0 := by linear_combination h₃ - h₂
  have ha : derivative a = 0 := by
    have hz : derivative a * (b - a) = 0 := by linear_combination h₂ - a * hab
    rcases mul_eq_zero.mp hz with h' | h'
    · exact h'
    rw [sub_eq_zero.mp h', ← two_mul] at hab
    exact (mul_eq_zero.mp hab).resolve_left (two_ne hp)
  have hb : derivative b = 0 := by simpa [ha] using hab
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact ha
  · exact hb
  · exact h₁

theorem symmetric_iff (hp : 3 ≤ p) (L : Square n (ZMod p)[X]) :
    Universal Matrix.IsSymm L ↔ Stationary L := by
  refine ⟨?_, fun h => stationary_universal h _⟩
  induction n with
  | zero => exact fun _ i => Fin.elim0 i
  | succ n ih =>
    match n with
    | 0 => exact symmetric_one
    | 1 => exact symmetric_two hp
    | m+2 =>
      intro h i j
      have lt : ({i, j} : Finset _).card < (Finset.univ : Finset (Fin (m+3))).card := by
        apply lt_of_le_of_lt (Finset.card_insert_le i {j})
        simp
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hk.1)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hk.2)
      exact ih _ (symmetric_restrict h k) a b

theorem full_iff (hp : 3 ≤ p) (L : Square n (ZMod p)[X]) :
    (∀ A : Square n (ZMod p), derivative (A.map C + L).det = 0) ↔ Stationary L :=
  ⟨fun h => (symmetric_iff hp L).mp (fun A _ => h A),
   fun h A => stationary_universal h (fun _ => True) A trivial⟩

theorem full_iff_normal (hp : 3 ≤ p) {L : Square n (ZMod p)[X]} {B : Square n (ZMod p)}
    (h : Interpolates L B) :
    (∀ A : Square n (ZMod p), derivative (A.map C + L).det = 0) ↔
      ∃ R : Square n (ZMod p)[X],
        L = (X ^ p : (ZMod p)[X]) • B.map C +
          (X ^ (p ^ 2) - X ^ p : (ZMod p)[X]) • R.map (expand (ZMod p) p) :=
  (full_iff hp L).trans (stationary_iff_normal h)

theorem symmetric_iff_normal (hp : 3 ≤ p) {L : Square n (ZMod p)[X]} {B : Square n (ZMod p)}
    (h : Interpolates L B) :
    Universal Matrix.IsSymm L ↔ ∃ R : Square n (ZMod p)[X],
      L = (X ^ p : (ZMod p)[X]) • B.map C +
        (X ^ (p ^ 2) - X ^ p : (ZMod p)[X]) • R.map (expand (ZMod p) p) :=
  (symmetric_iff hp L).trans (stationary_iff_normal h)

theorem derivative_iff_power (f : (ZMod p)[X]) :
    derivative f = 0 ↔ ∃ g : (ZMod p)[X], f = g ^ p := by
  rw [derivative_iff_expand]
  refine exists_congr fun g => ?_
  have he : frobenius (ZMod p) p = RingHom.id (ZMod p) :=
    RingHom.ext fun x => ZMod.pow_card x
  have e := map_frobenius_expand p g
  rw [he, Polynomial.map_id] at e
  rw [e]

theorem universal_iff_power (P : Square n (ZMod p) → Prop) (L : Square n (ZMod p)[X]) :
    Universal P L ↔ ∀ A, P A → ∃ g : (ZMod p)[X], (A.map C + L).det = g ^ p :=
  forall_congr' fun _ => imp_congr_right fun _ => derivative_iff_power _

end AlgebraicLifting.OddTensor.Lift
