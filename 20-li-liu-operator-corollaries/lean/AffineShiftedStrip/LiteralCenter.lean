import AffineShiftedStrip.GramObstruction

namespace AffineShiftedStrip.PrimeLayers
open Finset Filter Polynomial Places AffineShiftedStrip.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [Fintype K] {h : K[X]}

/-- Off-diagonal entry after the literal principal-character subtraction. -/
def literalEntry (h : K[X]) (a : ℝ) (m n : ℕ) :=
  let q := (Fintype.card K:ℝ)
  strip q a h.natDegree m n * q^(-((m:ℝ)+n)/2) *
    (pairCount (layer h m) (layer h n) h 1 mangoldt - (q^m*q^n)/totient h)

theorem gram_identity [Fintype (AdjoinRoot h)] (m n : ℕ) :
    let q := (Fintype.card K:ℝ)
    ∑ i, normalized h m i * normalized h n i =
      pairCount (layer h m) (layer h n) h 1 mangoldt / (q^m*q^n) := by
  dsimp only
  rw [← shifted_count m n 1 (1 : (AdjoinRoot h)ˣ) (by simp),count,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [normalized,div_mul_div_comm,perm,Equiv.coe_fn_mk,inv_one,Units.val_one,one_mul,add_zero]

theorem literal_lower (a : ℝ) (ha : a < 1/2) (m n : ℕ) [Fintype (AdjoinRoot h)]
    (ε : ℝ) (he : 0 < ε)
    (dev : ε ≤ |(∑ i, normalized h m i * normalized h n i) - 1/totient h|) :
    let q := (Fintype.card K:ℝ)
    ε/2 * q^(2*a*h.natDegree+(1/2-a)*m) * q^((1/2-a)*n) ≤ |literalEntry h a m n| := by
  let q := (Fintype.card K:ℝ)
  let d := (h.natDegree:ℝ)
  let P := pairCount (layer h m) (layer h n) h 1 mangoldt
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  have hp : 0 < q := by linarith
  have pos : 0 < q^m*q^n := by positivity
  rw [gram_identity m n] at dev
  have eq : P-q^m*q^n/totient h = (P/(q^m*q^n)-1/totient h)*(q^m*q^n) := by
    rw [sub_mul,div_mul_cancel₀ _ pos.ne']
    ring
  have lower : ε*(q^m*q^n) ≤ |P-q^m*q^n/totient h| := by
    rw [eq,abs_mul,abs_of_pos pos]
    exact mul_le_mul_of_nonneg_right dev pos.le
  have low := stripLower q a d m n hq (by unfold d; positivity) ha.le
  have sw : 0 < strip q a d m n := lt_of_lt_of_le (by positivity) low
  change ε/2*q^(2*a*d+(1/2-a)*m)*q^((1/2-a)*n) ≤
    |strip q a d m n * q^(-((m:ℝ)+n)/2) * (P-q^m*q^n/totient h)|
  rw [abs_mul,abs_of_pos (by positivity : 0 < strip q a d m n * q^(-((m:ℝ)+n)/2))]
  calc
    _ = (q^(2*a*d-a*((m:ℝ)+n))/2 * q^(-((m:ℝ)+n)/2))*(ε*(q^m*q^n)) := by
      rw [← Real.rpow_natCast q m,← Real.rpow_natCast q n,
        mul_assoc (ε/2), ← Real.rpow_add hp, ← Real.rpow_add hp]
      conv_rhs => rw [div_mul_eq_mul_div,← Real.rpow_add hp]
      rw [show 2*a*d + (1/2-a)*m + (1/2-a)*n =
        (2*a*d-a*((m:ℝ)+n) + -((m:ℝ)+n)/2) + ((m:ℝ)+n) by ring,Real.rpow_add hp]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right low (by positivity)) lower
      (by positivity) (by positivity)

/-- For every nonconstant modulus there is a fixed deficient row with a
geometric lower bound along an increasing sequence of larger columns. -/
theorem literal_unbounded (hh : h.Monic) (hu : ¬ IsUnit h) (a : ℝ) (ha : a < 1/2) :
    ∃ m : ℕ, 0 < m ∧ mass h m < (Fintype.card K:ℝ)^m ∧
      ∃ C : ℝ, 0 < C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᶠ n in atTop, m < φ n ∧ C*(Fintype.card K:ℝ)^((1/2-a)*φ n) ≤
        |literalEntry h a m (φ n)|) ∧
      Tendsto (fun n => |literalEntry h a m (φ n)|) atTop atTop := by
  let : Fintype (Singular.Monics K h.natDegree) := Fintype.ofEquiv _ (Singular.monicEquiv _ _).symm
  let : Fintype (AdjoinRoot h) := Fintype.ofEquiv _ (residues hh)
  obtain ⟨m,hm,loss,ε,he,φ,hφ,bound⟩ := discrepant_row hh hu
  let q := (Fintype.card K:ℝ)
  let C := ε/2 * q^(2*a*h.natDegree+(1/2-a)*m)
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  have hq' : 0 < q := by linarith
  have hc : 0 < C := by unfold C; positivity
  have large : ∀ᶠ n in atTop, C*q^((1/2-a)*φ n) ≤ |literalEntry h a m (φ n)| :=
    bound.mono (fun n hd => literal_lower a ha m (φ n) ε he hd)
  refine ⟨m,hm,loss,C,hc,φ,hφ,(hφ.tendsto_atTop.eventually_gt_atTop m).and large,
    tendsto_atTop_mono' atTop large ?_⟩
  exact Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop_of_base_gt_one q hq).comp
    (Tendsto.const_mul_atTop (sub_pos.mpr ha) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)))

end
end AffineShiftedStrip.PrimeLayers
