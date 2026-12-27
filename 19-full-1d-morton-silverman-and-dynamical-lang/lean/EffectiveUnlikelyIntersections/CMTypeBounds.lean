import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.CMTypeBounds

variable {Φ I C A : Type*}

/-- Logarithmic derivative at zero and the two absolute field discriminants. -/
def AveragedColmez (types : Finset Φ) (h : Φ → ℝ) (r : ℕ)
    (Lzero D Dplus : ℝ) : Prop :=
  ∑ i ∈ types, h i = types.card *
    (-(1/2)*Lzero - (1/4)*Real.log (D/Dplus) - (r:ℝ)/2 * Real.log (2*Real.pi))

def BostLower (types : Finset Φ) (h : Φ → ℝ) (loss : ℝ) : Prop :=
  ∀ i ∈ types, -loss ≤ h i

def CompletedEquation (Lzero Lone logRatio gammaTerm : ℝ) : Prop :=
  Lzero + Lone + logRatio + gammaTerm = 0

def HeckeTail (Lone r X : ℝ) : Prop :=
  |Lone| ≤ r*(1+2*Real.log X)

theorem derivative_lower {z w t Γ y r X : ℝ} (func : CompletedEquation z w t Γ)
    (tail : HeckeTail w r X) (disc : t ≤ y) (arch : Γ ≤ 6*r) :
    -(y + r*(1+2*Real.log X) + 6*r) ≤ z := by
  unfold CompletedEquation at func
  unfold HeckeTail at tail
  linarith only [func, (abs_le.mp tail).2, arch, disc]

theorem single_type [DecidableEq Φ] {T : Finset Φ} {h : Φ → ℝ} {r : ℕ}
    {z D Dplus loss : ℝ} (avg : AveragedColmez T h r z D Dplus)
    (bost : BostLower T h loss) {p : Φ} (hp : p ∈ T) :
    h p ≤ T.card *
      (-(1/2)*z - (1/4)*Real.log (D/Dplus) - (r:ℝ)/2 * Real.log (2*Real.pi))
      + ((T.erase p).card : ℝ)*loss := by
  have e : ∑ i ∈ T.erase p, -loss ≤ ∑ i ∈ T.erase p, h i :=
    Finset.sum_le_sum fun i hi => bost i (Finset.mem_of_mem_erase hi)
  rw [Finset.sum_const, nsmul_eq_mul] at e
  unfold AveragedColmez at avg
  linarith only [e, avg, Finset.add_sum_erase T h hp]

theorem upper_from_derivative [DecidableEq Φ] {T : Finset Φ} {h : Φ → ℝ} {r : ℕ}
    {z D Dplus loss M : ℝ} (avg : AveragedColmez T h r z D Dplus)
    (bost : BostLower T h loss) (der : -M ≤ z)
    (pos : 0 < Dplus) (cmp : Dplus ≤ D) {p : Φ} (hp : p ∈ T) :
    h p ≤ T.card * (M/2) + ((T.erase p).card : ℝ)*loss := by
  apply le_trans (single_type avg bost hp)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₁ := Real.log_nonneg ((one_le_div pos).mpr cmp)
  have h₂ := Real.log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  have h₃ := mul_nonneg (show 0 ≤ (r:ℝ)/2 by positivity) h₂
  linarith only [h₁, h₃, der]

/-- Use the height of the target in this direction of the isogeny theorem. -/
def IsogenyBound (isogenous : A → A → Prop) (degree : A → A → ℕ → Prop)
    (h : A → ℝ) (b : ℝ → ℕ) : Prop :=
  ∀ source target, isogenous source target →
    ∃ m, degree source target m ∧ m ≤ b (h target)

def IdealWitness (source : C → A) (target : A) (degree : A → A → ℕ → Prop)
    (cl : I → C) (norm : I → ℕ) (classes : Finset C) : Prop :=
  ∀ i ∈ classes, ∀ m, degree (source i) target m → ∃ J, cl J = i ∧ norm J = m

def IdealCounting (norm : I → ℕ) (r : ℕ) (ideals : ℕ → Finset I) : Prop :=
  ∀ m, (∀ J, norm J ≤ m → J ∈ ideals m) ∧ (ideals m).card ≤ 2^(2*r) * m^2

theorem count_classes [DecidableEq C] {iso : A → A → Prop}
    {deg : A → A → ℕ → Prop} {h : A → ℝ} {b : ℝ → ℕ}
    {source : C → A} {target : A} {cl : I → C} {norm : I → ℕ}
    {classes : Finset C} {r : ℕ} {ideals : ℕ → Finset I}
    (isog : IsogenyBound iso deg h b)
    (rep : IdealWitness source target deg cl norm classes)
    (cnt : IdealCounting norm r ideals) (related : ∀ i ∈ classes, iso (source i) target) :
    classes.card ≤ 2^(2*r) * b (h target)^2 := by
  let M := b (h target)
  have inc : classes ⊆ (ideals M).image cl := by
    intro i hi
    obtain ⟨m, hm, le⟩ := isog _ _ (related i hi)
    obtain ⟨J, hc, he⟩ := rep i hi m hm
    exact Finset.mem_image.mpr ⟨J, (cnt M).1 J (he.le.trans le), hc⟩
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (cnt M).2)

def RelativeClassEstimate (D h r U : ℕ) : Prop :=
  D ≤ ((216*U)^r * h)^4

theorem field_bound {D h r U b : ℕ} (an : RelativeClassEstimate D h r U)
    (num : h ≤ 2^(2*r)*b^2) :
    D ≤ ((216*U)^r * (2^(2*r)*b^2))^4 :=
  Nat.le_trans an (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ num) 4)

def FaltingsComparison (source target : ℝ) (degree : ℕ) : Prop :=
  |source - target| ≤ Real.log degree / 2

theorem compare_product {x y H : ℝ} {m W : ℕ}
    (iso : FaltingsComparison x y m) (h : y ≤ H) (hm : 0 < m) (bound : m ≤ W) :
    x ≤ H + Real.log W / 2 := by
  unfold FaltingsComparison at iso
  have g := Real.log_le_log (show 0 < (m:ℝ) by exact_mod_cast hm)
    (show (m:ℝ) ≤ W by exact_mod_cast bound)
  linarith only [g, h, (abs_le.mp iso).2]

/-- No divisibility of the estimated degree by the actual degree is required. -/
theorem order_bound {disc sub maximal m W rank R D : ℕ}
    (index : disc ≤ sub) (scale : sub = m^(2*rank)*maximal)
    (deg : m ≤ W) (pos : 1 ≤ W) (size : rank ≤ R) (prod : maximal ≤ D) :
    disc ≤ W^(2*R)*D := by
  rw [scale] at index
  exact index.trans (Nat.mul_le_mul ((Nat.pow_le_pow_left deg _).trans
    (Nat.pow_le_pow_right pos (Nat.mul_le_mul_left _ size))) prod)

end EffectiveUnlikelyIntersections.CMTypeBounds

#print axioms EffectiveUnlikelyIntersections.CMTypeBounds.derivative_lower
#print axioms EffectiveUnlikelyIntersections.CMTypeBounds.single_type
#print axioms EffectiveUnlikelyIntersections.CMTypeBounds.upper_from_derivative
#print axioms EffectiveUnlikelyIntersections.CMTypeBounds.count_classes
#print axioms EffectiveUnlikelyIntersections.CMTypeBounds.field_bound
#print axioms EffectiveUnlikelyIntersections.CMTypeBounds.compare_product
#print axioms EffectiveUnlikelyIntersections.CMTypeBounds.order_bound
