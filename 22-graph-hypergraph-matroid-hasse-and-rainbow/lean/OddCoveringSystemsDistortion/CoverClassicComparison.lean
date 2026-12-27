import Mathlib
import OddCoveringSystemsDistortion.CoverProcess
import OddCoveringSystemsDistortion.CoverClassicBernoulli
import OddCoveringSystemsDistortion.CoverClassicHinge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def sqStage (p : ℕ) : Stage := (p, 1, sqDelta p)

def sqLaw : List ℕ → (ℕ → ℚ) → ℚ
  | [], f => f 0
  | p :: ps, f => sqLaw ps (fun k => (1 - sqProb p) * f k + sqProb p * f (k+1))

theorem sqLaw_add (ps : List ℕ) (f g : ℕ → ℚ) :
    sqLaw ps (fun k => f k + g k) = sqLaw ps f + sqLaw ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    rw [sqLaw, sqLaw, sqLaw, ← ih]
    congr 1
    funext k
    ring

theorem sqLaw_mul (ps : List ℕ) (c : ℚ) (f : ℕ → ℚ) :
    sqLaw ps (fun k => c * f k) = c * sqLaw ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rw [sqLaw, sqLaw, ← ih]
    congr 1
    funext k
    ring

theorem sqLaw_zero (ps : List ℕ) : sqLaw ps (fun _ => 0) = 0 := by
  induction ps <;> simp_all [sqLaw]

theorem sqHinge_double (t u : ℚ) : sqHinge t (2*u) = 2 * sqHinge (t/2) u := by
  rw [sqHinge, sqHinge, mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 2), mul_zero]
  congr 1
  ring

theorem sqLaw_cons (p : ℕ) (ps : List ℕ) (t : ℚ) :
    sqLaw (p :: ps) (fun k => sqHinge t (2^k)) =
      (1 - sqProb p) * sqLaw ps (fun k => sqHinge t (2^k)) +
      sqProb p * (2 * sqLaw ps (fun k => sqHinge (t/2) (2^k))) := by
  simp only [sqLaw, pow_succ', sqHinge_double, sqLaw_add, sqLaw_mul]

theorem sqProfile_fibre (L : List Class) {p : ℕ} {r : List Stage}
    (h : 3 ≤ p) (hv : Valid (sqStage p :: r)) (a : ℕ → ℕ) (x : ℕ) (t : ℚ) :
    meanR ((sqStage p).1 ^ (sqStage p).2.1)
      (fun y => weight L (sqStage p) r x y *
        sqHinge t (sqScore (sizeQ (sqStage p :: r)) a (x + sizeQ r * y))) ≤
      (1 - sqProb p) * sqHinge t (sqScore (sizeQ r) a x) +
      sqProb p / 2 * sqHinge t (2 * sqScore (sizeQ r) a x) +
      sqProb p / 2 * sqHinge t (2 * sqScore (sizeQ r) (fun d => a (d*p)) x) := by
  obtain ⟨hp,_,_,_,hc,_⟩ := valid_cons.mp hv
  have hj : (sqStage p).1 ^ (sqStage p).2.1 = p := pow_one p
  rw [hj] at hc
  rw [sizeQ, hj]
  refine sqHinge_step hc hp a x (weight L (sqStage p) r x) _ _
    (fun y _ => weight_nonneg L hv x y) ?_ (sqProb_bounds h).1 ?_
  · simpa only [hj] using weight_total L hv x
  intro y _
  have hq : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  apply le_trans (weight_le L hv x y)
  change 1 / (1 - sqDelta p) ≤ sqProb p * p
  rw [sqProb, ← div_div, div_mul_cancel₀ _ hq.ne']

/-- Hinge comparison for a whole family containing one residue for every divisor. -/
theorem sqComparison (L : List Class) (ps : List ℕ)
    (h : ∀ p ∈ ps, 3 ≤ p) (hv : Valid (ps.map sqStage)) (a : ℕ → ℕ) (t : ℚ) :
    expect L (ps.map sqStage)
      (fun x => sqHinge t (sqScore (sizeQ (ps.map sqStage)) a x)) ≤
    sqLaw ps (fun k => sqHinge t (2^k)) := by
  induction ps generalizing a t with
  | nil =>
    rw [List.map_nil, expect_nil, sqLaw, sqScore, sizeQ, Nat.divisors_one, Finset.sum_singleton]
    simp [mark, bitR, Nat.mod_one]
  | cons p ps ih =>
    have h₀ := h p (by simp)
    rw [List.map_cons] at hv ⊢
    have hv' := valid_tail hv
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hv'
    rw [expect_cons L hv, sqLaw_cons]
    apply le_trans (expect_mono L hv' (fun x => sqProfile_fibre L h₀ hv a x t))
    simp only [expect_add, expect_mul, sqHinge_double]
    obtain ⟨hb,hb'⟩ := sqProb_bounds h₀
    have h1 := mul_le_mul_of_nonneg_left (ih' a t) (sub_nonneg.mpr hb')
    have h2 := mul_le_mul_of_nonneg_left (ih' a (t/2)) hb
    have h3 := mul_le_mul_of_nonneg_left (ih' (fun d => a (d*p)) (t/2)) hb
    linarith only [h1,h2,h3]

theorem sqCharge_eq {p : ℕ} (h : 3 ≤ p) (x : ℚ) :
    charge (x / p) (sqDelta p) = sqProb p * sqHinge (p * sqDelta p) x := by
  have hp : (0 : ℚ) < p := Nat.cast_pos.mpr (by omega)
  have hd : 0 < 1 - sqDelta p := by linarith [(sqDelta_bounds h).2]
  unfold charge sqProb sqHinge
  rw [show x / p - sqDelta p = (x - p * sqDelta p) / p by field_simp]
  rcases le_total (x - p * sqDelta p) 0 with hz | hz
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hz hp.le), max_eq_left hz, zero_div, mul_zero]
  rw [max_eq_right (div_nonneg hz hp.le), max_eq_right hz]
  field_simp

theorem sqPrice_snoc (ps : List ℕ) (p : ℕ) (f : ℕ → ℚ) :
    sqPrice f (ps ++ [p]) = sqPrice (sqStep p f) ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih => rw [List.cons_append, sqPrice, sqPrice, ih]

theorem sqLaw_step (ps : List ℕ) (p : ℕ) (f : ℕ → ℚ) :
    sqLaw ps (sqStep p f) = sqLaw ps (sqBill p) + sqLaw (p :: ps) f := by
  rw [sqLaw, ← sqLaw_add]
  congr 1
  funext k
  exact add_assoc _ _ _

theorem sqStage_transfer (L : List Class) {p : ℕ} {ps : List ℕ}
    (hp : 3 ≤ p) (hps : ∀ q ∈ ps, 3 ≤ q)
    (hv : Valid (sqStage p :: ps.map sqStage)) (a : ℕ → ℕ)
    (ha : ∀ x, alpha L (sqStage p) (ps.map sqStage) x ≤
      sqScore (sizeQ (ps.map sqStage)) a x / p) :
    stageMass L (sqStage p) (ps.map sqStage) ≤ sqLaw ps (sqBill p) := by
  rw [stage_identity L hv]
  have hd : 0 ≤ 1 - sqDelta p := by linarith [(sqDelta_bounds hp).2]
  have he : sqBill p = fun k => sqProb p * sqHinge (p * sqDelta p) (2^k) :=
    funext fun _ => sqCharge_eq hp _
  rw [he, sqLaw_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sqComparison L ps hps (valid_tail hv) a _) (sqProb_bounds hp).1)
  rw [← expect_mul]
  refine expect_mono L (valid_tail hv) (fun x => ?_)
  rw [← sqCharge_eq hp]
  exact div_le_div_of_nonneg_right
    (max_le_max le_rfl (sub_le_sub (ha x) le_rfl)) hd

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.sqLaw_add
#print axioms OddCoveringSystemsDistortion.sqLaw_mul
#print axioms OddCoveringSystemsDistortion.sqLaw_zero
#print axioms OddCoveringSystemsDistortion.sqHinge_double
#print axioms OddCoveringSystemsDistortion.sqLaw_cons
#print axioms OddCoveringSystemsDistortion.sqProfile_fibre
#print axioms OddCoveringSystemsDistortion.sqComparison
#print axioms OddCoveringSystemsDistortion.sqCharge_eq
#print axioms OddCoveringSystemsDistortion.sqPrice_snoc
#print axioms OddCoveringSystemsDistortion.sqLaw_step
#print axioms OddCoveringSystemsDistortion.sqStage_transfer
