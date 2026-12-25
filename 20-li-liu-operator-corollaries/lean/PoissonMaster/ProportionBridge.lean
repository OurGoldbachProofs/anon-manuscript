import PoissonMaster.Proportions

namespace PoissonMaster
open Finset
noncomputable section
set_option maxHeartbeats 1200000

/-- The constants in the two losses can be fixed before taking the family limit. -/
theorem strictTransfer (b B G K C ξ mass tail cap p score : ℝ)
    (hb : 0 < b) (hgap : 0 < b*B-G) (hcap : 0 < cap)
    (lower : b*B-G ≤ b*score)
    (upper : score ≤ 2*(cap*p+tail/K)+C*ξ^2*mass)
    (trunc : b*(2*(tail/K)+C*ξ^2*mass) ≤ (b*B-G)/2) :
    0 < (b*B-G)/(4*b*cap) ∧ (b*B-G)/(4*b*cap) ≤ p := by
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [lower, trunc, mul_le_mul_of_nonneg_left upper hb.le]

theorem truncationPoint (score phi A V C ξ K cap c : ℝ) (g : Prop) [Decidable g]
    (hcap : 0 ≤ cap) (ha : 0 ≤ A) (hv : 0 ≤ V) (hc : 0 ≤ c)
    (hk : 0 < K) (bound : phi ≤ c*A) (cut : V ≤ K → phi ≤ cap)
    (gap : score ≤ 2*(if g then phi else 0) + C*ξ^2*A) :
    score ≤ 2*((if g then cap else 0) + c*A*V/K)+C*ξ^2*A := by
  have tail : 0 ≤ c*A*V/K := by positivity
  by_cases h : g
  · simp only [h, ↓reduceIte] at gap ⊢
    rcases le_total V K with h'|h'
    · linarith [cut h']
    have h1 : c*A ≤ c*A*V/K := (le_div_iff₀ hk).mpr
      (mul_le_mul_of_nonneg_left h' (by positivity))
    linarith
  simp only [h, ↓reduceIte] at gap ⊢
  linarith

theorem centeredCauchy {ι : Type*} (S : Finset ι) (w Y : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ S, w i * Y i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * Y i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*Y i)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] using h

theorem goodMoments (p V z r : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (good : z^2 ≤ p*r) (bad : z^2 ≤ (1-p)*(V-r)) :
    z ≤ Real.sqrt (p*(1-p)*V) ∧ r ≤ V-z^2/(1-p) := by
  have h1 : 0 < 1-p := by linarith
  constructor
  · have h2 : z^2 ≤ p*(1-p)*V := by
      linarith only [mul_le_mul_of_nonneg_left bad hp, mul_le_mul_of_nonneg_left good h1.le]
    exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
  rw [le_sub_comm, div_le_iff₀ h1, mul_comm]
  exact bad

theorem goodQuadratic (p V z r : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (hv : 0 ≤ V) (hv1 : V ≤ 1) (good : z^2 ≤ p*r) (bad : z^2 ≤ (1-p)*(V-r)) :
    p+2*z+r ≤ p*(1-V)+2*Real.sqrt (p*(1-p)*V)+V := by
  obtain ⟨hz,hr⟩ := goodMoments p V z r hp hu good bad
  let t := Real.sqrt (p*(1-p)*V)
  have h1 : 0 < 1-p := by linarith
  have ht : t^2 = p*(1-p)*V := Real.sq_sqrt (by positivity)
  have ht' : t ≤ 1-p := by
    nlinarith only [ht, mul_le_mul_of_nonneg_left hv1 (show 0 ≤ p*(1-p) by positivity),
      mul_le_mul_of_nonneg_right (show p ≤ 1-p by linarith) h1.le, h1]
  have aux : 2*z-z^2/(1-p) ≤ 2*t-p*V := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1]
    linarith only [ht, mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ 2*(1-p)-z-t by change z ≤ t at hz; linarith)]
  change _ ≤ p*(1-V)+2*t+V
  linarith only [aux, hr]

theorem thirdIncreasing (p w V b : ℝ) (h : p ≤ w) (hw : w ≤ 1/2)
    (hv : 0 ≤ V) (hv1 : V ≤ 1) (hb : 0 ≤ b) :
    2*b*p*(1-V)+4*b*Real.sqrt (p*(1-p)*V) ≤
      2*b*w*(1-V)+4*b*Real.sqrt (w*(1-w)*V) := by
  have : 0 ≤ 1-V := by linarith
  have hq : p*(1-p) ≤ w*(1-w) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-w-p by linarith)]
  gcongr

namespace Proportions

def variance3 (f : List ℚ) : ℚ :=
  let g := f.map fun x => x/1000
  integral (0::prod [0,1,-1] (prod g g))

def target3 (f : List ℚ) (b k loss : ℚ) : ℚ :=
  let g := f.map fun x => x/1000
  2*b*integral (prod [0,1,-1] g) - integral (prod [0,1,-1] (prod g g)) -
    b*(loss+2-k)*variance3 f

/-- The unweighted linear statistic is centered. The two inequalities are
Cauchy on the good set and its complement. The last field is the comparison
of the explicit-formula score with the mass on the good set. -/
structure LinearData (f : List ℚ) (b k loss : ℚ) (p z r : ℝ) : Prop where
  nonneg : 0 ≤ p
  good : z^2 ≤ p*r
  bad : z^2 ≤ (1-p)*((variance3 f : ℝ)-r)
  comparison : (target3 f b k loss : ℝ)+2*(b:ℝ)*variance3 f ≤ 2*(b:ℝ)*(p+2*z+r)

theorem thirdBridge {f : List ℚ} {b k loss w : ℚ} {p z r : ℝ}
    (hb : 0 < b) (data : LinearData f b k loss p z r)
    (cert : third f b k loss w = true) : (w : ℝ) < p := by
  have raw : 0 < variance3 f ∧ variance3 f < 1 ∧ 0 < w ∧ w < 1/2 ∧
      0 < target3 f b k loss - 2*b*w*(1-variance3 f) ∧
      16*b^2*w*(1-w)*variance3 f < (target3 f b k loss - 2*b*w*(1-variance3 f))^2 :=
    of_decide_eq_true cert
  let V := variance3 f
  let T := target3 f b k loss
  have hcast : 0 < (V:ℝ) ∧ (V:ℝ) < 1 ∧ 0 < (w:ℝ) ∧ (w:ℝ) < ((1/2:ℚ):ℝ) ∧
      0 < (T:ℝ) - 2*b*w*(1-(V:ℝ)) ∧
      16*(b:ℝ)^2*w*(1-w)*V < ((T:ℝ) - 2*b*w*(1-(V:ℝ)))^2 := by exact_mod_cast raw
  obtain ⟨hv,hv1,hw,hw1,hT,hsq⟩ := hcast
  norm_num at hw1
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  by_contra! h
  obtain ⟨hp,hg,hc,hd⟩ := data
  change (T:ℝ)+2*(b:ℝ)*V ≤ _ at hd
  have hs := goodQuadratic p V z r hp (h.trans hw1.le) hv.le hv1.le hg hc
  have hi := thirdIncreasing p w V b h hw1.le hv.le hv1.le hbr.le
  have : 0 ≤ 1-(w:ℝ) := by linarith
  have he := Real.sq_sqrt (show 0 ≤ (w:ℝ)*(1-w)*V by positivity)
  have ht : 4*(b:ℝ)*Real.sqrt ((w:ℝ)*(1-w)*V) < (T:ℝ) - 2*b*w*(1-(V:ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ 2 hT.le
    linarith only [hsq, congrArg (fun x => 16*(b:ℝ)^2*x) he]
  linarith only [ht,hi,hd,mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(b:ℝ) by positivity)]

theorem soThird {p z r : ℝ}
    (data : LinearData [496,-853,1115,-871,287] (1/2) 2 (1/2) p z r) :
    0.014130 < p := by
  convert thirdBridge (by decide +kernel) data half.1 using 1
  norm_num

theorem uspThird {p z r : ℝ}
    (data : LinearData [399,-422,388,-245,72] (2/5) (5/2) 0 p z r) :
    0.013783 < p := by
  convert thirdBridge (by decide +kernel) data half.2 using 1
  norm_num

end Proportions
end
end PoissonMaster
