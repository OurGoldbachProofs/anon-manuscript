import Mathlib
import EffectiveDiscriminantsAndMalle.ZeroMajorant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.RelativeLimits

def classCut (m q ell : ℝ) : Prop :=
  Real.log 2 + q/2 + ell ≤ m * Real.log (2*Real.pi)

theorem classCut_of_identity (m q ell unitFactor logRelative : ℝ)
    (hu : 2 ≤ unitFactor) (hr : logRelative ≤ 0)
    (hc : logRelative = Real.log unitFactor + q/2 + ell - m * Real.log (2*Real.pi)) :
    classCut m q ell := by
  unfold classCut
  linarith only [Real.log_le_log (by norm_num) hu, hr, hc]

/-- The prime cost T is retained in the real subfield bound. -/
theorem absorb {m q ell : ℝ} (D : ZeroMajorant.HadamardData m q ell)
    (hm : 0 < m) (hq : 0 ≤ q) (h : classCut m q ell)
    (f w T C P tail : ℝ) (hw : 0 ≤ w) (hf : f ≤ q)
    (poitou : m*C-P+T ≤ f)
    (arch : 0.06262 ≤ ZeroMajorant.gammaJet D.zetaThree)
    (euler : -(w*T+m*tail) ≤ ZeroMajorant.jet D.e₀ D.e₁ D.e₂ D.e₃) :
    (0.46416-w)*q + m*(0.06262-1.83788+w*C-tail) + Real.log 2 ≤ w*P := by
  have b := ZeroMajorant.coefficients.2.2.2.2.2.1
  unfold classCut at h
  linarith only [ZeroMajorant.sum_zeros D, h, mul_le_mul_of_nonneg_left arch hm.le,
    mul_le_mul_of_nonneg_left (poitou.trans hf) hw, mul_le_mul_of_nonneg_right b.le hq,
    mul_le_mul_of_nonneg_left ZeroMajorant.upper_log_tau.le hm.le, euler]

theorem degree {m : ℕ} {q ell f T : ℝ}
    (D : ZeroMajorant.HadamardData m q ell)
    (hm : 0 < m) (hq : 0 ≤ q) (h : classCut m q ell) (hf : f ≤ q)
    (poitou : (m:ℝ)*4.30649-27.46101+T ≤ f)
    (arch : 0.06262 ≤ ZeroMajorant.gammaJet D.zetaThree)
    (euler : -(0.46416*T+(m:ℝ)*0.003422) ≤ ZeroMajorant.jet D.e₀ D.e₁ D.e₂ D.e₃) :
    2*m ≤ 108 := by
  have h' := absorb D (by exact_mod_cast hm) hq h f 0.46416 T 4.30649
    27.46101 0.003422 (by norm_num) hf poitou arch euler
  by_contra! big
  have hb : (55:ℝ) ≤ m := by exact_mod_cast (show 55 ≤ m by omega)
  linarith only [h', hb, Real.log_two_gt_d9]

theorem upper_root {m : ℕ} {q ell f T R : ℝ}
    (D : ZeroMajorant.HadamardData m q ell)
    (hm : 3 ≤ m) (hq : 0 ≤ q) (h : classCut m q ell) (hf : f ≤ q)
    (poitou : (m:ℝ)*3.93935-14.72555+T ≤ f)
    (arch : 0.06262 ≤ ZeroMajorant.gammaJet D.zetaThree)
    (euler : -(0.1*T+(m:ℝ)*0.56554) ≤ ZeroMajorant.jet D.e₀ D.e₁ D.e₂ D.e₃)
    (root : 2*(m:ℝ)*R = q+f) : Real.exp R < 429 := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h' := absorb D (by linarith only [hm']) hq h f 0.1 T 3.93935
    14.72555 0.56554 (by norm_num) hf poitou arch euler
  have hl := ZeroMajorant.lower_log 7 1 (45/384) (by norm_num)
  norm_num at hl
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [h', hm', hf, root, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m),
    Real.log_two_gt_d9]

theorem quartic_root {q ell f R J : ℝ} (D : ZeroMajorant.HadamardData 2 q ell)
    (hq : 0 ≤ q) (h : classCut 2 q ell) (hf : f ≤ q)
    (arch : J-ZeroMajorant.gammaJet D.zetaThree ≤ 1.52058)
    (euler : -2*J ≤ ZeroMajorant.jet D.e₀ D.e₁ D.e₂ D.e₃)
    (root : 4*R = q+f) : Real.exp R < 658 := by
  have hl := ZeroMajorant.lower_log 3 4 (10/648) (by norm_num)
  norm_num at hl
  have h' := ZeroMajorant.uniform D (by norm_num) hq J arch euler
  unfold classCut at h
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  linarith only [hl, h', h, hf, root, Real.log_two_gt_d9, ZeroMajorant.upper_log_tau]

theorem combination (m C₁ C₂ T₁ T₂ P₁ P₂ f : ℝ) (hm : 0 ≤ m)
    (u : m*C₁-P₁+T₁ ≤ f) (v : m*C₂-P₂+T₂ ≤ f)
    (hc : 200*4.30649 ≤ 199*C₁+C₂) (hp : 199*P₁+P₂ ≤ 200*27.46101) :
    m*4.30649-27.46101+(199*T₁+T₂)/200 ≤ f := by
  linarith only [mul_le_mul_of_nonneg_left hc hm, u,v,hp]

theorem distribute {ι : Type} (s : Finset ι) (u v loss : ι → ℝ)
    (w m tail : ℝ) (h : ∀ i ∈ s, loss i ≤ w*u i+v i) (ht : ∑ i ∈ s, v i ≤ m*tail) :
    (∑ i ∈ s, loss i) ≤ w*(∑ i ∈ s, u i)+m*tail := by
  have h' := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  exact h'.trans (by gcongr)

end EffectiveDiscriminantsAndMalle.RelativeLimits

#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.classCut_of_identity
#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.absorb
#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.degree
#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.upper_root
#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.quartic_root
#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.combination
#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.distribute
#print axioms EffectiveDiscriminantsAndMalle.RelativeLimits.classCut
