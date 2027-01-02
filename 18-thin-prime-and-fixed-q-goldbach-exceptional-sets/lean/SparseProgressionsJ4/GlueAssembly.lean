module
public import SparseProgressionsJ4.MainAssembly
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
def Task1 : Prop :=
∀ q h : ℕ, q ≠ 0 →
  let U := (Finset.range q).filter (fun x => x.Coprime q ∧ (x+h).Coprime q)
  (U.card : ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (if p ∣ h then 1 else 2 : ℝ) / p) ∧
  ((q : ℝ) / q.totient)^2 * U.card / q =
    ∏ p ∈ q.primeFactors, if p ∣ h then (p : ℝ)/(p-1) else 1 - 1/((p : ℝ)-1)^2

def Task2 : Prop :=
∀ (s : Finset ℕ) (x : ℕ → ℝ) (v C : ℝ), 0 < v → v ≤ 1 → 0 ≤ C →
  let f := fun t : ℝ => t^(1/5 : ℝ) * Real.log (3/t)^(4/5 : ℝ)
  (∀ i : ℕ, ∑ j ∈ s with v/2^(i+1) < |x j| ∧ |x j| ≤ v/2^i, x j^2 ≤ C * f (v/2^i)) →
  ∑ j ∈ s with |x j| ≤ v, x j^2 ≤ C * f v / (1-(1/2:ℝ)^(1/5:ℝ))^2

def Task3 : Prop :=
∀ (N : ℕ) [NeZero N] (F : ZMod N → ℂ),
  let a := fun j : ZMod N => ∑ n : ZMod N, F n *
    Complex.exp (2 * Real.pi * Complex.I * ((j*n).val : ℂ) / N)
  let c := fun b : ZMod N => ∑ n : ZMod N, F (n+b) * star (F n)
  ∑ j : ZMod N, ‖a j‖^4 = (N : ℝ) * ∑ b : ZMod N, ‖c b‖^2

def Task4 : Prop :=
∀ (k : ℕ) (x y : ℝ) (color : Fin (2*k) → ℤ → Bool),
  (2*k : ℝ) * |x-y| < 1 →
  let A := Finset.univ.filter (fun i : Fin (2*k) =>
    color i ⌊x + (i.val : ℝ)/(2*k)⌋ = true)
  let B := Finset.univ.filter (fun i : Fin (2*k) =>
    color i ⌊y + (i.val : ℝ)/(2*k)⌋ = false)
  (if k < A.card then 1 else 0 : ℕ) * (if k < B.card then 1 else 0) = 0

theorem normalizeTail (localLaw : Task1) (q h : ℕ) (hq : q ≠ 0)
    (s : Finset ℕ) (t : ℕ → ℝ) (v C : ℝ)
    (input : TailInput s t v C) :
    TailInput s (fun i => scale q h * t i) v
      ((∏ p ∈ q.primeFactors, factor p h)^2 * C) := by
  have e : scale q h = ∏ p ∈ q.primeFactors, factor p h := by
    simpa [scale, rows, hit, factor, ← Finset.sum_filter] using (localLaw q h hq).2
  constructor
  simp only [mul_pow, ← Finset.mul_sum, e]
  apply (mul_le_mul_of_nonneg_left input.tailMoment (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem bandFromLevels (levels : Task2) (s : Finset ℕ) (x : ℕ → ℝ) (v C : ℝ)
    (hv : 0 < v) (h : v ≤ 1) (hc : 0 ≤ C)
    (bands : ∀ i : ℕ, ∑ j ∈ s with v/2^(i+1) < |x j| ∧ |x j| ≤ v/2^i,
      x j^2 ≤ C * rate (v/2^i)) :
    BandInput (s.filter fun j => |x j| ≤ v) (fun _ => 0) x v (C / (1-decay)^2) := by
  constructor
  intro i
  cases i with
  | zero =>
    simp only [pow_zero, div_one, Finset.filter_true]
    rw [div_mul_eq_mul_div]
    exact levels s x v C hv h hc bands
  | succ i =>
    have hp : 0 < v/2^(i+1) := by positivity
    have hl := Real.log_pos (show 1 < 3/(v/2^(i+1)) by
      rw [lt_div_iff₀ hp, one_mul, div_lt_iff₀ (by positivity)]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i+1)])
    simp only [Nat.zero_ne_add_one, Finset.filter_false, Finset.sum_empty]
    unfold rate
    positivity

theorem fourthFromCorrelation (fourier : Task3) (N : ℕ) [NeZero N] (F : ZMod N → ℂ)
    (B : ℝ) (h : ∑ b : ZMod N, ‖∑ n : ZMod N, F (n+b) * star (F n)‖^2 ≤ B) :
    ∑ j : ZMod N, ‖∑ n : ZMod N, F n *
      Complex.exp (2 * Real.pi * Complex.I * ((j*n).val : ℂ) / N)‖^4 ≤ (N : ℝ)*B :=
  (fourier N F).trans_le (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem eraseSegment (grid : Task4) (k : ℕ) (color : Fin (2*k) → ℤ → Bool)
    (S : Finset ℕ) (x y : ℕ → ℝ) (h : ∀ j ∈ S, (2*k : ℝ) * |x j-y j| < 1) :
    let pass := fun (z : ℝ) (b : Bool) =>
      if k < (Finset.univ.filter (fun i : Fin (2*k) =>
        color i ⌊z + (i.val : ℝ)/(2*k)⌋ = b)).card then 1 else 0
    ∑ j ∈ S, pass (x j) true * pass (y j) false = (0 : ℕ) := by
  exact Finset.sum_eq_zero fun j hj => grid k (x j) (y j) color (h j hj)

end SparseProgressionsJ4
