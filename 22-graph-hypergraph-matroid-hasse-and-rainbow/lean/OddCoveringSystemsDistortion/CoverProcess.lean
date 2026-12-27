import Mathlib
import OddCoveringSystemsDistortion.CoverDefs
import OddCoveringSystemsDistortion.CoverFibres

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- A prime, a height and a rational threshold. The most recent stage is first. -/
abbrev Stage := ℕ × ℕ × ℚ

def sizeQ : List Stage → ℕ
  | [] => 1
  | s :: t => sizeQ t * s.1 ^ s.2.1

def Valid : List Stage → Prop
  | [] => True
  | s :: t => s.1.Prime ∧ 0 < s.2.1 ∧ 0 < s.2.2 ∧ s.2.2 ≤ 1/2 ∧
      Nat.Coprime (s.1 ^ s.2.1) (sizeQ t) ∧ Valid t

def arrived (L : List Class) (N M n : ℕ) : Bool :=
  decide (∃ c ∈ L, c.2 ∣ M ∧ ¬c.2 ∣ N ∧ n % c.2 = c.1 % c.2)

def newBad (L : List Class) (s : Stage) (t : List Stage) : ℕ → Bool :=
  arrived L (sizeQ t) (sizeQ (s :: t))

def alpha (L : List Class) (s : Stage) (t : List Stage) (x : ℕ) : ℚ :=
  meanR (s.1 ^ s.2.1) (fun y => bitR (newBad L s t (x + sizeQ t * y)))

def weight (L : List Class) (s : Stage) (t : List Stage) (x y : ℕ) : ℚ :=
  tilt (alpha L s t x) s.2.2 (newBad L s t (x + sizeQ t * y))

/-- Probability mass on the representatives 0 through sizeQ t minus one. -/
def pointMass (L : List Class) : List Stage → ℕ → ℚ
  | [], _ => 1
  | s :: t, z => pointMass L t (z % sizeQ t) *
      weight L s t (z % sizeQ t) (z / sizeQ t) / (↑(s.1 ^ s.2.1 : ℕ) : ℚ)

def expect (L : List Class) (t : List Stage) (f : ℕ → ℚ) : ℚ :=
  ∑ x ∈ Finset.range (sizeQ t), pointMass L t x * f x

variable {s : Stage} {t : List Stage} {L : List Class} {f g : ℕ → ℚ}

theorem valid_cons : Valid (s :: t) ↔ s.1.Prime ∧ 0 < s.2.1 ∧ 0 < s.2.2 ∧
    s.2.2 ≤ 1/2 ∧ Nat.Coprime (s.1 ^ s.2.1) (sizeQ t) ∧ Valid t := by rw [Valid]

theorem valid_tail (hv : Valid (s :: t)) : Valid t := (valid_cons.mp hv).2.2.2.2.2

theorem block_pos (hv : Valid (s :: t)) : 0 < s.1 ^ s.2.1 :=
  pow_pos (valid_cons.mp hv).1.pos _

theorem sizeQ_pos (hv : Valid t) : 0 < sizeQ t := by
  induction t with
  | nil => exact Nat.one_pos
  | cons s t ih => exact Nat.mul_pos (ih (valid_tail hv)) (block_pos hv)

theorem alpha_bounds (L : List Class) (hv : Valid (s :: t)) (x : ℕ) :
    0 ≤ alpha L s t x ∧ alpha L s t x ≤ 1 := by
  refine ⟨mean_nonneg (fun _ _ => (bit_bounds _).1), ?_⟩
  exact (mean_mono (fun _ _ => (bit_bounds _).2)).trans_eq (mean_const (block_pos hv) 1)

theorem weight_bounds (L : List Class) (hv : Valid (s :: t)) (x y : ℕ) :
    0 ≤ weight L s t x y ∧ weight L s t x y ≤ boost (alpha L s t x) s.2.2 ∧
      boost (alpha L s t x) s.2.2 ≤ 1 / (1 - s.2.2) := by
  have h := alpha_bounds L hv x
  obtain ⟨_, _, hd, hd', _⟩ := valid_cons.mp hv
  exact tilt_bounds h.1 h.2 hd.le hd' _

theorem weight_nonneg (L : List Class) (hv : Valid (s :: t)) (x y : ℕ) :
    0 ≤ weight L s t x y := (weight_bounds L hv x y).1

theorem weight_le (L : List Class) (hv : Valid (s :: t)) (x y : ℕ) :
    weight L s t x y ≤ 1 / (1 - s.2.2) :=
  (weight_bounds L hv x y).2.1.trans (weight_bounds L hv x y).2.2

theorem weight_total (L : List Class) (hv : Valid (s :: t)) (x : ℕ) :
    meanR (s.1 ^ s.2.1) (weight L s t x) = 1 := by
  obtain ⟨_, _, hd, hd', _⟩ := valid_cons.mp hv
  exact fibre_total (b := fun y => newBad L s t (x + sizeQ t * y)) (block_pos hv)
    rfl (alpha_bounds L hv x).1 hd.le hd'

theorem pointMass_nonneg (L : List Class) (hv : Valid t) (n : ℕ) : 0 ≤ pointMass L t n := by
  induction t generalizing n with
  | nil => exact zero_le_one
  | cons s t ih =>
    rw [pointMass]
    exact div_nonneg (mul_nonneg (ih (valid_tail hv) _) (weight_nonneg L hv _ _))
      (by positivity)

theorem expect_nil (L : List Class) (f : ℕ → ℚ) : expect L [] f = f 0 := by
  simp [expect, sizeQ, pointMass]

theorem expect_cons (L : List Class) (hv : Valid (s :: t)) (f : ℕ → ℚ) :
    expect L (s :: t) f =
    expect L t (fun x => meanR (s.1 ^ s.2.1)
      (fun y => weight L s t x y * f (x + sizeQ t * y))) := by
  have hn := sizeQ_pos (valid_tail hv)
  rw [expect, sizeQ, split_range hn, expect]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := Finset.mem_range.mp hx
  simp only [meanR, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pointMass, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  ring

theorem expect_total (L : List Class) (hv : Valid t) : expect L t (fun _ => 1) = 1 := by
  induction t with
  | nil => rw [expect_nil]
  | cons s t ih =>
    rw [expect_cons L hv]
    simp only [mul_one, weight_total L hv]
    exact ih (valid_tail hv)

theorem expect_mono (L : List Class) (hv : Valid t) (h : ∀ n, f n ≤ g n) :
    expect L t f ≤ expect L t g :=
  Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h n) (pointMass_nonneg L hv n)

theorem expect_add (L : List Class) (t : List Stage) (f g : ℕ → ℚ) :
    expect L t (fun n => f n + g n) = expect L t f + expect L t g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_mul (L : List Class) (t : List Stage) (c : ℚ) (f : ℕ → ℚ) :
    expect L t (fun n => c * f n) = c * expect L t f := by
  simp only [expect, Finset.mul_sum, mul_left_comm c]

theorem expect_sum {ι : Type} (L : List Class) (t : List Stage) (s' : Finset ι)
    (F : ι → ℕ → ℚ) :
    expect L t (fun n => ∑ i ∈ s', F i n) = ∑ i ∈ s', expect L t (F i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem old_marginal (L : List Class) (hv : Valid (s :: t))
    (h : ∀ x y, f (x + sizeQ t * y) = f x) :
    expect L (s :: t) f = expect L t f := by
  rw [expect_cons L hv]
  congr 1
  funext x
  simp_rw [h, mul_comm _ (f x)]
  rw [mean_mul, weight_total L hv, mul_one]

def stageMass (L : List Class) (s : Stage) (t : List Stage) : ℚ :=
  expect L (s :: t) (fun n => bitR (newBad L s t n))

theorem stage_identity (L : List Class) (hv : Valid (s :: t)) :
    stageMass L s t = expect L t (fun x => charge (alpha L s t x) s.2.2) := by
  rw [stageMass, expect_cons L hv]
  congr 1
  funext x
  exact fibre_bad (b := fun y => newBad L s t (x + sizeQ t * y)) rfl
    (alpha_bounds L hv x).1 (valid_cons.mp hv).2.2.1.le

theorem stage_first (L : List Class) (hv : Valid (s :: t)) :
    stageMass L s t ≤ expect L t (alpha L s t) := by
  rw [stage_identity L hv]
  obtain ⟨_, _, hd, hd', _⟩ := valid_cons.mp hv
  exact expect_mono L (valid_tail hv) fun x =>
    charge_le (alpha_bounds L hv x).1 (alpha_bounds L hv x).2 hd.le hd'

theorem stage_second (L : List Class) (hv : Valid (s :: t)) :
    stageMass L s t ≤ 1 / (4 * s.2.2 * (1 - s.2.2)) *
      expect L t (fun x => alpha L s t x ^ 2) := by
  rw [stage_identity L hv, ← expect_mul]
  obtain ⟨_, _, hd, hd', _⟩ := valid_cons.mp hv
  exact expect_mono L (valid_tail hv) fun _ => charge_second hd hd' _

def lossSum (L : List Class) : List Stage → ℚ
  | [] => 0
  | s :: t => lossSum L t + stageMass L s t

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.valid_cons
#print axioms OddCoveringSystemsDistortion.valid_tail
#print axioms OddCoveringSystemsDistortion.block_pos
#print axioms OddCoveringSystemsDistortion.sizeQ_pos
#print axioms OddCoveringSystemsDistortion.alpha_bounds
#print axioms OddCoveringSystemsDistortion.weight_bounds
#print axioms OddCoveringSystemsDistortion.weight_nonneg
#print axioms OddCoveringSystemsDistortion.weight_le
#print axioms OddCoveringSystemsDistortion.weight_total
#print axioms OddCoveringSystemsDistortion.pointMass_nonneg
#print axioms OddCoveringSystemsDistortion.expect_nil
#print axioms OddCoveringSystemsDistortion.expect_cons
#print axioms OddCoveringSystemsDistortion.expect_total
#print axioms OddCoveringSystemsDistortion.expect_mono
#print axioms OddCoveringSystemsDistortion.expect_add
#print axioms OddCoveringSystemsDistortion.expect_mul
#print axioms OddCoveringSystemsDistortion.expect_sum
#print axioms OddCoveringSystemsDistortion.old_marginal
#print axioms OddCoveringSystemsDistortion.stage_identity
#print axioms OddCoveringSystemsDistortion.stage_first
#print axioms OddCoveringSystemsDistortion.stage_second
