import AffineShiftedStrip.AxisTwist
import AffineShiftedStrip.SignedDeletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace AffineShiftedStrip.Deletion.OddChain
open Finset
noncomputable section

variable {R : Type} [CommRing R] [Fintype R]
  (C : OddChain R) (ψ : AddChar R ℂ)
local notation "M" => N (R:=R)

/-- Two independent pairs of midpoint twists. All five sums in corr,
    B and coeff use counting measure. -/
def raw (A c H r t r' t' : R) :=
  corr ψ A univ (B ψ (coeff ψ c H r t) univ) (B ψ (coeff ψ c H r' t') univ)

def K (c : R) := 8*(C.e+1:ℝ)^2*M^3*C.loss c

theorem Kle (c : R) : 0 ≤ C.K c := by
  have := C.posQ
  have := posN (R:=R)
  unfold K loss
  positivity

variable [DecidableEq R]

theorem full (hψ : ψ.IsPrimitive) (c H r t : R) (s T : Finset R) :
    ∑ a ∈ T, ‖B ψ (coeff ψ c H r t) s a‖^2 ≤ C.K c * Real.sqrt M := by
  have hn := posN (R:=R)
  have hq := C.posQ
  refine (C.full_energy ψ hψ _ _ _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (C.coeff_energy ψ hψ c H r t) (by positivity)) ?_
  unfold K loss
  linarith only [show 0 ≤ (C.e+1:ℝ)^2*M^3*C.Q^min (C.e/2) (C.v c)*Real.sqrt M by positivity]

theorem restricted (hψ : ψ.IsPrimitive) (c H r t A : R) (j w : ℕ) (h : j+w ≤ C.v A) :
    ∑ a ∈ C.layer j, ‖B ψ (coeff ψ c H r t) (C.low w) a‖^2 ≤ C.K c * C.Q^(C.v A) := by
  have hn := posN (R:=R)
  have hq := C.posQ
  refine (C.low_energy ψ hψ _ _ _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (C.coeff_energy ψ hψ c H r t) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ C.Qle h) (C.Kle c))
  unfold K loss
  have he : (C.e+1:ℝ) ≤ (C.e+1:ℝ)^2 := le_self_pow₀ (by simp) (by decide)
  linear_combination 8*M^3*C.Q^min (C.e/2) (C.v c)*C.Q^(j+w)*he

theorem layer_bound (hψ : ψ.IsPrimitive) (A c H r t r' t' : R)
    (ha : 2*C.v A + 2 ≤ C.e) (j : ℕ) (hj : j ≤ C.v A) :
    ‖corr ψ A (C.layer j) (B ψ (coeff ψ c H r t) univ)
      (B ψ (coeff ψ c H r' t') univ)‖ ≤
    2*C.K c*Real.sqrt (Real.sqrt M)*Real.sqrt (C.Q^C.v A) := by
  let w := (C.v A - j)/2
  have hw : C.v A < j + 2*(w+1) := by unfold w; omega
  have h : j+w ≤ C.v A := by unfold w; omega
  rw [C.split_layer ψ hψ A ha _ _ j w hj hw]
  refine (norm_add_le _ _).trans ((add_le_add
    (cs ψ A _ _ _ _ _ (C.restricted ψ hψ c H r t A j w h)
      (C.full ψ hψ c H r' t' univ (C.layer j)))
    (cs ψ A _ _ _ _ _ (C.full ψ hψ c H r t (C.high w) (C.layer j))
      (C.restricted ψ hψ c H r' t' A j w h))).trans_eq ?_)
  simp only [Real.sqrt_mul (C.Kle c)]
  linear_combination 2*Real.sqrt (Real.sqrt M)*Real.sqrt (C.Q^C.v A) * Real.sq_sqrt (C.Kle c)

/-- Unnormalized nontrivial-twist estimate before the saving on the
    number of choices of the character. -/
theorem small_twist (hψ : ψ.IsPrimitive) (A c H r t r' t' : R)
    (ha : 2*C.v A + 2 ≤ C.e) :
    ‖raw ψ A c H r t r' t'‖ ≤
      2*(C.e+1:ℝ)*C.K c*Real.sqrt (Real.sqrt M)*Real.sqrt (C.Q^C.v A) := by
  unfold raw
  rw [C.decompose ψ hψ A ha]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun j hj => C.layer_bound ψ hψ A c H r t r' t' ha j
      (Nat.le_of_lt_succ (mem_range.mp hj)))).trans ?_)
  rw [nsmul_eq_mul,card_range,Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_right (show (C.v A+1:ℝ) ≤ C.e+1 by
    exact_mod_cast Nat.add_le_add_right (C.bounded A) 1) (by have := C.Kle c; positivity)).trans_eq ?_
  ring

theorem large_twist (hψ : ψ.IsPrimitive) (A c H r t r' t' : R) :
    ‖raw ψ A c H r t r' t'‖ ≤ C.K c*Real.sqrt M := by
  refine (cs ψ A _ _ _ _ _ (C.full ψ hψ c H r t univ univ)
    (C.full ψ hψ c H r' t' univ univ)).trans_eq ?_
  rw [← sq,Real.sq_sqrt (by have := C.Kle c; positivity)]

/-- Normalized local five-axis correlation. For small depth a the
    unfunded factor is q^(a/2), with no unit requirement on H or c. -/
theorem internal_small (hψ : ψ.IsPrimitive) (A c H r t r' t' : R)
    (hv : 2 ≤ C.e) (ha : 4*C.v A < C.e) :
    ‖raw ψ A c H r t r' t'‖ / M^5 ≤
      16*(C.e+1:ℝ)^3 * C.loss c * Real.sqrt (Real.sqrt M) *
        Real.sqrt (C.Q^C.v A) / M^2 := by
  have h := C.small_twist ψ hψ A c H r t r' t' (by omega)
  have hn := posN (R:=R)
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  unfold K
  field_simp
  ring

/-- One factor q^(-v/4) beyond q^(-3v/2), paying q^(-a) for the
    reduced conductor. The nested square root is q^(v/4). -/
theorem internal_quarter (hψ : ψ.IsPrimitive) (A c H r t r' t' : R)
    (hv : 2 ≤ C.e) :
    ‖raw ψ A c H r t r' t'‖ / M^5 / C.Q^C.v A ≤
      16*(C.e+1:ℝ)^3*C.loss c * Real.sqrt (Real.sqrt M) / M^2 := by
  have hn := posN (R:=R)
  have hq := C.posQ
  have hl : 0 ≤ C.loss c := by unfold loss; positivity
  rw [div_le_iff₀ (by positivity : 0 < C.Q^C.v A)]
  by_cases h : 4*C.v A < C.e
  · refine (C.internal_small ψ hψ A c H r t r' t' hv h).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀
      (one_le_pow₀ C.Qle) (by decide)⟩
  have h₁ : Real.sqrt (Real.sqrt M) ≤ C.Q^C.v A := by
    rw [Real.sqrt_le_iff,Real.sqrt_le_iff,C.sizeR,← pow_mul,← pow_mul]
    exact ⟨by positivity,by positivity,pow_le_pow_right₀ C.Qle (by omega)⟩
  have h₂ : Real.sqrt M ≤ Real.sqrt (Real.sqrt M)*C.Q^C.v A := by
    exact le_trans (le_of_eq (by rw [← sq,Real.sq_sqrt (by positivity)] :
      Real.sqrt M = Real.sqrt (Real.sqrt M)*Real.sqrt (Real.sqrt M)))
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  refine le_trans (div_le_div_of_nonneg_right
    ((C.large_twist ψ hψ A c H r t r' t').trans
      (mul_le_mul_of_nonneg_left h₂ (C.Kle c))) (by positivity)) ?_
  have h₃ : 8*(C.e+1:ℝ)^2 ≤ 16*(C.e+1:ℝ)^3 := by
    gcongr <;> norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hl) (Real.sqrt_nonneg _))
      (sq_nonneg M)) (by positivity))
  unfold K
  field_simp
  linarith

end
end AffineShiftedStrip.Deletion.OddChain
