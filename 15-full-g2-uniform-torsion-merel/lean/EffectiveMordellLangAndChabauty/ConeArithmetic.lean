module

public import EffectiveMordellLangAndChabauty.ConeCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

/-- Rational brackets for the metric constants. Here w is a positive
lower bound for the small-height cutoff. The other three inputs bound
the constant, linear error and height ceiling from above. -/
def coneThreshold (c l : ℚ) : ℚ := max 1 (max (16 * c) ((16 * l) ^ 2))

def coneRadiusIndex (t w : ℚ) : ℕ := Nat.sqrt ⌈t / w⌉₊ + 1

def coneShellIndex (z t : ℚ) : ℕ := Nat.log 4 ⌈z / t⌉₊ + 1

/-- An executable bound, requiring no real-number comparisons. -/
def mordellLangBound (B r : ℕ) (w c l z : ℚ) : ℕ :=
  let t := coneThreshold c l
  B * (2 * coneRadiusIndex t w + 1) ^ r + coneShellIndex z t * 5 ^ r

lemma coneRadiusSuffices (t : ℚ) {w : ℚ} (hw : 0 < w) :
    t ≤ (coneRadiusIndex t w : ℚ) ^ 2 * w := by
  apply (div_le_iff₀ hw).mp
  apply (Nat.le_ceil _).trans
  exact_mod_cast (Nat.lt_succ_sqrt' ⌈t / w⌉₊).le

lemma coneShellsSuffice (z : ℚ) {t : ℚ} (ht : 0 < t) :
    z ≤ 4 ^ coneShellIndex z t * t := by
  apply (div_le_iff₀ ht).mp
  apply (Nat.le_ceil _).trans
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) ⌈z / t⌉₊).le

variable {G : Type*} [AddCommGroup G] {g r : ℕ} {v : G →+ RankSpace r}
  {S : Set G} {C L : ℝ} {a : ℚ} {frame : ℝ} {B : ℕ}
  {k disc truncated big : G → ℝ} {ε : ℚ} {K A D H : ℝ}

/-- Any certified rational enclosures can be used. There is no need
to decide whether any of the enclosed real numbers is an integer. -/
theorem rationalMordellLang (diag : MumfordDiagonal v S g C L)
    (small : UniformLangHeight (ntSquare v) a frame B)
    (data : TruncatedHeight (ntSquare v) S k disc truncated big ε K A D H)
    {w c l z : ℚ} (hw : 0 < w) (low : (w : ℝ) ≤ (a : ℝ) * frame)
    (hc : C ≤ c) (hl : L ≤ l) (hz : max (A * K + D) H ≤ z) :
    S.Finite ∧ S.ncard ≤ mordellLangBound B r w c l z := by
  let t := coneThreshold c l
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have tc : 16 * (c : ℝ) ≤ t := by
    have h : 16 * c ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    exact_mod_cast h
  have tl : (16 * (l : ℝ)) ^ 2 ≤ t := by
    have h : (16 * l) ^ 2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast h
  have thresholdC := (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16)).trans tc
  have thresholdL : (16 * L) ^ 2 ≤ t := by
    apply le_trans _ tl
    have hL := diag.slope
    gcongr
  refine effectiveMordellLang diag small data (T := (t : ℝ)) (by exact_mod_cast ht)
    thresholdC thresholdL (m := coneRadiusIndex t w) (N := coneShellIndex z t) ?_ ?_
  · have m : (t : ℝ) ≤ (coneRadiusIndex t w : ℝ) ^ 2 * (w : ℝ) :=
      by exact_mod_cast coneRadiusSuffices t hw
    exact m.trans (mul_le_mul_of_nonneg_left low (sq_nonneg _))
  · exact hz.trans (by exact_mod_cast coneShellsSuffice z ht)

omit [AddCommGroup G] in
/-- Sufficient arithmetic data for the comparison term. In the empty
boundary case over a fixed field the slope β can be zero. A pullback
from the marked line needs a strict saving in the truncated count. -/
theorem truncationFromSlopes (h : G → ℝ) (Z : Finset G)
    {α β γ E F I : ℝ} (he : 0 < ε) (gap : β + (ε : ℝ) * γ < α)
    (estimate : ∀ P ∈ S, P ∉ Z →
      k P ≤ disc P + truncated P + (ε : ℝ) * big P + K)
    (canonical : ∀ P ∈ S, P ∉ Z → α * h P - E ≤ k P)
    (radical : ∀ P ∈ S, P ∉ Z → disc P + truncated P ≤ β * h P + F)
    (ample : ∀ P ∈ S, P ∉ Z → big P ≤ γ * h P + I)
    (special : ∀ P ∈ S, P ∈ Z → h P ≤ H) :
    let M := (α - β - (ε : ℝ) * γ)⁻¹
    Nonempty (TruncatedHeight h S k disc truncated big ε K M
      (M * (E + F + (ε : ℝ) * I)) H) := by
  have pos : 0 < α - β - (ε : ℝ) * γ := by linarith only [gap]
  refine ⟨⟨Z, he, (inv_pos.mpr pos).le, estimate, ?_, special⟩⟩
  intro P hp hz
  rw [← mul_add, le_inv_mul_iff₀ pos]
  have ep : (0 : ℝ) < ε := by exact_mod_cast he
  have hb := mul_le_mul_of_nonneg_left (ample P hp hz) ep.le
  linarith only [canonical P hp hz, radical P hp hz, hb]


#print axioms coneRadiusSuffices
#print axioms coneShellsSuffice
#print axioms rationalMordellLang
#print axioms truncationFromSlopes

end EffectiveMordellLangAndChabauty
