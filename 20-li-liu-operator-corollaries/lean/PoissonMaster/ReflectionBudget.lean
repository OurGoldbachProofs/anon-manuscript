import PoissonMaster.ReflectionLaw
import PoissonMaster.SignReflection
import PoissonMaster.SignAnalytic

namespace PoissonMaster.Reflection
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1600000

def m (s : ℝ) := 213/100 + 2/25*s
def discount (s : ℝ) :=
  if s ≤ 1/2 then (1-(1-2*s)/(2*m s))*((1-2*s)^3/6-1/400)/(m s)^2 else 0
def mass (s x y : ℝ) := (1-s)*x^2+y^2

/-- x is the constant value, y is the norm of the mean-zero part. -/
def inverseBound (s x y : ℝ) :=
  ((1-s)^2/(2*m s)-discount s)*x^2 +
    (1-s)*(117/1000*(Real.sqrt (1-s)*x)*y+307/1000*y^2)

theorem flat (s : ℝ) (hs : 0 ≤ s) :
    (1/(2*m s)+1/500+2)*(1-s)^2-discount s ≤
      (221/100+2/25*s)*(1-s)^2 := by
  unfold discount
  split
  next h => exact (SOS.Reflection.parent s hs h).le
  next h =>
    have hm : 217/100 ≤ m s := by unfold m; linarith
    have hx : 1/(2*m s) ≤ 24/100 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith

theorem local_bound (s x y : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    2*((1-s)*x)^2 + inverseBound s x y + s*m s*mass s x y ≤
      221/100*mass s x y - (1-s)*y^2/8 := by
  have a := mul_le_mul_of_nonneg_right (flat s hs) (sq_nonneg x)
  have b := mul_le_mul_of_nonneg_left
    (SOS.Analytic.remainder (Real.sqrt (1-s)*x) y) (sub_nonneg.mpr ht)
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht)] at b
  have c := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr ht)) (sq_nonneg y)
  unfold inverseBound mass
  rw [div_eq_mul_one_div ((1-s)^2)]
  have h : s*m s = s*(213/100+2/25*s) := rfl
  rw [h]
  linarith only [a,b,c]

variable {ι κ π : Type*} [Fintype ι] [Fintype κ] [Fintype π]

def Bins.correction (B : Bins ι κ) (v : ι → ℝ) := (B.energy v 1 - B.energy v (-1))/4

/-- All analytic estimates used in the finite comparison are visible here.
The edge estimate deals with the inverse quadratic form after child allocation. -/
structure Allocation (T : Test ι) (B : Bins ι κ) (π : Type*) [Fintype π] where
  mixed : T.k = 2
  slope : T.slope = -(1/2)
  prices : ∀ i j, 1 < B.cost i + B.cost j → 1 ≤ T.cost i * T.cost j
  s : π → ℝ
  interval : ∀ p, s p ∈ Set.Icc (0:ℝ) 1
  x : π → ℝ
  y : π → ℝ
  child : π → ℝ
  shares : π → ℝ
  norm : T.G = ∑ p, mass (s p) (x p) (y p)
  center : (∑ i, T.v i ^ 2) = ∑ p, ((1-s p)*x p)^2
  account : 2*T.E - B.correction T.v = ∑ p, shares p
  parent : ∀ p, shares p - child p ≤ inverseBound (s p) (x p) (y p)
  deletion : ∑ p, child p ≤ ∑ p, s p * m (s p) * mass (s p) (x p) (y p)

theorem reflected_charge (T : Test ι) (B : Bins ι κ)
    (prices : ∀ i j, 1 < B.cost i + B.cost j → 1 ≤ T.cost i * T.cost j) :
    B.correction T.v ≤ T.charge / 2 := by
  have l := signedGram B.gram B.contracted T.cost T.v T.nonneg
    (fun i j hij => prices i j (lt_of_not_ge fun h => hij (B.zero_zone i j h)))
  have q := (le_abs_self _).trans l
  rw [← (B.fair_energy _).2] at q
  unfold Bins.correction Test.charge
  linarith only [q]

theorem allocation_bound {T : Test ι} {B : Bins ι κ} (A : Allocation T B π) :
    T.benefit ≤ 221/100*T.G - (∑ p, (1-A.s p)*(A.y p)^2)/8 := by
  have hi (p : π) : 2*((1-A.s p)*A.x p)^2 + (A.shares p - A.child p) +
      A.s p*m (A.s p)*mass (A.s p) (A.x p) (A.y p) ≤
      221/100*mass (A.s p) (A.x p) (A.y p) - (1-A.s p)*(A.y p)^2/8 := by
    exact le_trans (add_le_add_left (add_le_add_right (A.parent p) _) _)
      (local_bound _ _ _ (A.interval p).1 (A.interval p).2)
  have h := sum_le_sum (s := univ) (fun p _ => hi p)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,
    ← sum_div,← A.norm,← A.center,← A.account] at h
  rw [Test.benefit,A.mixed,A.slope,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [h,A.deletion,reflected_charge T B A.prices]

theorem mixed_wall {T : Test ι} {B : Bins ι κ} (A : Allocation T B π) :
    T.benefit ≤ 221/100*T.G :=
  (allocation_bound A).trans (sub_le_self _ (div_nonneg
    (sum_nonneg fun p _ => mul_nonneg (sub_nonneg.mpr (A.interval p).2) (sq_nonneg _))
    (by norm_num)))

/-- Use exactly the same strict inequality and the same family of tests
for the necessary exponent and the positive-proportion conclusion. -/
theorem reflectedMaster {τ : Type*} {I C P : τ → Type*}
    [∀ j, Fintype (I j)] [∀ j, Fintype (C j)] [∀ j, Fintype (P j)]
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {W : ∀ j, WickSystem (I j) Ω} {T : ∀ j, Test (I j)}
    {F : ∀ j, Formula (W j) (T j)} (H : ∀ j, (F j).Truncation)
    {B : ∀ j, Bins (I j) (C j)} (A : ∀ j, Allocation (T j) (B j) (P j))
    (l : Filter τ) [l.NeBot] (x b V G : ℝ)
    (hx : 0 ≤ x) (hg : 0 < G) (budget : b ≤ 2*x/(1+2*x))
    (hb : Tendsto (fun j => (T j).b) l (𝓝 b))
    (hv : Tendsto (fun j => (T j).benefit) l (𝓝 V))
    (hG : Tendsto (fun j => (T j).G) l (𝓝 G))
    (strict : G < b*V) :
    50/121 < x ∧ ∃ j, ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ (H j).probability ξ n := by
  have upper : V ≤ 221/100*G := le_of_tendsto_of_tendsto' hv
    (hG.const_mul (221/100)) fun j => mixed_wall (A j)
  have bp : 0 ≤ b := ge_of_tendsto' hb fun j => (T j).positive.le
  have vp : 0 ≤ V := le_of_not_gt fun e =>
    (hg.trans strict).not_ge (mul_nonpos_of_nonneg_of_nonpos bp e.le)
  exact ⟨SOS.Reflection.necessary _ _ _ _ hx hg rfl upper
    (strict.trans_le (mul_le_mul_of_nonneg_right budget vp)),
    poissonMaster H l b V G hb hv hG strict⟩

end
end PoissonMaster.Reflection
