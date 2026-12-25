import AffineShiftedStrip.SquareCorrelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace AffineShiftedStrip.Deletion.OddChain
open Finset
noncomputable section

variable {R : Type} [CommRing R] [Fintype R]
  (C : OddChain R) (ψ : AddChar R ℂ)
local notation "M" => N (R:=R)

def layer (i : ℕ) : Finset R := {x | C.v x = i}
def low (w : ℕ) : Finset R := {x | C.v x ≤ w}
def high (w : ℕ) : Finset R := {x | w < C.v x}
def deep (i : ℕ) : Finset R := {x | i < C.v x}
def B (G : R → ℂ) (s : Finset R) (a : R) := packet ψ G s (-(a^2))
def corr (A : R) (s : Finset R) (F G : R → ℂ) :=
  ∑ a ∈ s, ψ (A*a) * F a * starRingEnd ℂ (G a)

theorem posN : 0 < M := by unfold N; positivity
theorem posQ : 0 < C.Q := lt_of_lt_of_le zero_lt_one C.Qle
theorem posE {I : Type} [Fintype I] (G : I → ℂ) : 0 ≤ energy G := sum_nonneg fun _ _ => sq_nonneg _

theorem cs (A : R) (s : Finset R) (F G : R → ℂ) (U V : ℝ)
    (hf : ∑ a ∈ s, ‖F a‖^2 ≤ U) (hg : ∑ a ∈ s, ‖G a‖^2 ≤ V) :
    ‖corr ψ A s F G‖ ≤ Real.sqrt U * Real.sqrt V := by
  have hu : 0 ≤ U := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hf
  rw [← Real.sqrt_mul hu]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,AddChar.norm_apply,RCLike.norm_conj,one_mul]
  exact Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq s (fun a => ‖F a‖)
    (fun a => ‖G a‖)).trans (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) hu))

variable [DecidableEq R]

theorem full_energy (hψ : ψ.IsPrimitive) (G : R → ℂ) (s T : Finset R) :
    ∑ a ∈ T, ‖B ψ G s a‖^2 ≤ 2*(C.e+1:ℝ)*(M*Real.sqrt M) * energy G := by
  have hn := posN (R:=R)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => sq_nonneg _)) (schur ψ G s (fun a => -(a^2)) _ (by positivity) ?_)
  intro y _
  refine le_trans ?_ (C.weightedRoot y)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => norm_nonneg _)) (sum_le_sum ?_)
  intro x _
  let u := x^2-y^2
  have h : kernel ψ (fun a => -(a^2)) u = starRingEnd ℂ (gauss ψ u 0) := by
    simp only [kernel,gauss,map_sum,← AddChar.map_neg_eq_conj,zero_mul,add_zero,neg_mul]
    exact sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [h,RCLike.norm_conj]
  exact Real.le_sqrt_of_sq_le (C.gauss_estimate ψ hψ _ _)

/-- Orthogonality after releasing a squared axis on the depth-t layer.
    The other square has depth at most w before squaring. -/
theorem low_energy (hψ : ψ.IsPrimitive) (G : R → ℂ) (t w : ℕ) :
    ∑ a ∈ C.layer t, ‖B ψ G (C.low w) a‖^2 ≤ 4*M*C.Q^(t+w) * energy G := by
  have hn := posN (R:=R)
  have hq := C.posQ
  have d : (∑ a, ‖packet ψ G (C.low w) (-a)‖^2) ≤ 2*C.Q^w*M*energy G := by
    refine schur ψ G _ (fun a => -a) _ (by positivity) ?_
    intro y _
    have he (x : R) : ‖kernel ψ (fun a => -a) (x^2-y^2)‖ =
        if x^2 = y^2 then M else 0 := by
      simp only [kernel,neg_mul,← mul_neg,AddChar.sum_mulShift _ hψ,neg_eq_zero,sub_eq_zero]
      split <;> simp [N]
    simp_rw [he]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hn.le
    unfold Q
    exact_mod_cast C.fibers (C.low w) w (fun _ h => (mem_filter.mp h).2) (y^2)
  have d' := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2*C.Q^t)
  refine le_trans ?_ (d'.trans_eq (by rw [pow_add]; ring))
  rw [← sum_fiberwise (C.layer t) (fun a => a^2),mul_sum]
  apply sum_le_sum
  intro z _
  have hf := C.fibers (C.layer t) t (fun _ h => (mem_filter.mp h).2.le) z
  have hg (a : R) (ha : a ∈ (C.layer t).filter (fun a => a^2 = z)) :
      ‖B ψ G (C.low w) a‖^2 = ‖packet ψ G (C.low w) (-z)‖^2 := by rw [B,(mem_filter.mp ha).2]
  rw [sum_congr rfl hg,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold Q
  exact_mod_cast hf

end
end AffineShiftedStrip.Deletion.OddChain
