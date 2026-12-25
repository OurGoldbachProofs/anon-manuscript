import PoissonMaster.WickLimit
import PoissonMaster.ProportionBridge
import PoissonMaster.QuadraticTiers
import PoissonMaster.BetaIntegrals
import PoissonMaster.Trials
import PoissonMaster.CubicTrial
import PoissonMaster.Affine
import PoissonMaster.Barriers
import PoissonMaster.Conductors
import PoissonMaster.SchurBudget

/-! Finite, normalized Wick tests. A layer is a basis index. The deterministic
pairing inputs are the squared norm, the signed zero zone and the expectation
of the single inserted prime column. All three limits use the same family. -/
namespace PoissonMaster
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

structure Test (ι : Type*) where
  b : ℝ
  positive : 0 < b
  k : ℝ
  slope : ℝ
  epsilon : ℝ
  v : ι → ℝ
  cost : ι → ℝ
  nonneg : ∀ i, 0 ≤ cost i
  G : ℝ
  E : ℝ

namespace Test
variable (T : Test ι)
def charge := ∑ i, T.cost i * T.v i ^ 2
def benefit := T.k*(∑ i, T.v i^2) - |T.slope| * T.charge + 2*T.E
def margin := T.b*T.benefit-T.G
def required (sign : ℝ) := T.k+T.epsilon/2+T.slope*sign
end Test

/-- Mass is the unscaled Fourier norm. The prime observable is evaluated
against the random Fourier test. The error is allowed to depend on the member. -/
structure Formula (W : WickSystem ι Ω) (T : Test ι) where
  mass : ∀ n, Ω n → ℝ
  prime : ∀ n, Ω n → ℝ
  error : ∀ n, Ω n → ℝ
  Z : ∀ n, Ω n → ℝ
  explicitFormula : ∀ n d, Z n d = mass n d/T.b + T.epsilon/2*(W.amplitude T.v n d)^2 -
    2*prime n d + error n d
  errorLimit : Tendsto (fun n => W.mean n (error n)) atTop (𝓝 0)
  normalized : ∀ n, W.mean n (fun _ => 1) = 1
  wick : W.WickPairing
  massPairing : Tendsto (fun n => W.mean n (mass n)) atTop (𝓝 T.G)
  insertionPairing : Tendsto (fun n => W.mean n (prime n)) atTop (𝓝 T.E)
  zone : ∀ i j, T.cost i*T.cost j < 1 →
    Tendsto (fun n => W.gram n i j) atTop (𝓝 0)

namespace Formula
variable {W : WickSystem ι Ω} {T : Test ι} (F : Formula W T)

def score (n : ℕ) (d : Ω n) :=
  T.required (W.sign n d) * (W.amplitude T.v n d)^2 - F.Z n d

def unsigned (n : ℕ) :=
  T.b*(T.k * W.energy T.v n + 2*W.mean n (F.prime n) - W.mean n (F.error n)) -
    W.mean n (F.mass n)

theorem expansion (n : ℕ) :
    T.b * W.mean n (F.score n) =
      F.unsigned n + T.b * T.slope * W.signed T.v T.v n := by
  unfold score unsigned Test.required WickSystem.energy WickSystem.signed WickSystem.mean
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [F.explicitFormula]
  have := T.positive
  field_simp
  ring

theorem unsignedLimit :
    Tendsto F.unsigned atTop (𝓝 (T.b*(T.k*(∑ i, T.v i^2)+2*T.E)-T.G)) := by
  have h := (((((F.wick T.v).const_mul T.k).add (F.insertionPairing.const_mul 2)).sub
    F.errorLimit).const_mul T.b).sub F.massPairing
  rw [sub_zero] at h
  exact h

theorem signedLower (t : ℝ) (ht : t < T.margin) :
    ∀ᶠ n in atTop, t < T.b * W.mean n (F.score n) := by
  let D := T.margin-t
  have hD : 0 < D := sub_pos.mpr ht
  have hb := T.positive
  let ε := D/(2*(1+T.b*|T.slope|))
  have he : 0 < ε := by unfold ε; positivity
  have hp := W.eventualPenalty F.wick T.cost T.v T.nonneg F.zone ε he
  have hu := F.unsignedLimit.eventually_const_le
    (show T.b*(T.k*(∑ i, T.v i^2)+2*T.E)-T.G - D/2 <
      T.b*(T.k*(∑ i, T.v i^2)+2*T.E)-T.G by linarith)
  filter_upwards [hp,hu] with n hn hn'
  change |W.signed T.v T.v n| < T.charge+ε at hn
  have hmul := mul_le_mul_of_nonneg_left hn.le
    (show 0 ≤ T.b*|T.slope| by positivity)
  have hneg := neg_le_abs (T.b*T.slope*W.signed T.v T.v n)
  rw [abs_mul,abs_mul,abs_of_pos hb] at hneg
  have exactCost : ε*(2*(1+T.b*|T.slope|)) = D := div_mul_cancel₀ _ (by positivity)
  have d : D = T.b*(T.k*(∑ i, T.v i^2)-|T.slope| * T.charge+2*T.E)-T.G-t := rfl
  rw [F.expansion]
  linarith only [d, he, exactCost, hn', hmul, hneg]

/-- Gap estimates and two first-moment bounds. No convergence assumption
is made on the good-set probabilities. -/
structure Truncation where
  good : ℝ → ∀ n, Ω n → Bool
  A : ∀ n, Ω n → ℝ
  V : ∀ n, Ω n → ℝ
  cap : ℝ → ℝ
  C : ℝ
  M : ℝ
  cpos : 0 ≤ C
  mpos : 0 < M
  apos : ∀ n d, 0 ≤ A n d
  vpos : ∀ n d, 0 ≤ V n d
  capPos : ∀ K, 0 < K → 0 < cap K
  momentA : ∀ᶠ n in atTop, W.mean n (A n) ≤ M
  momentAV : ∀ᶠ n in atTop, W.mean n (fun d => A n d*V n d) ≤ M
  center : ∀ n d, W.amplitude T.v n d ^ 2 ≤ C*A n d
  compact : ∀ K, 0 < K → ∀ n d, V n d ≤ K → W.amplitude T.v n d ^ 2 ≤ cap K
  gap : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ᶠ n in atTop, ∀ d,
    F.score n d ≤ 2*(if good ξ n d then W.amplitude T.v n d ^ 2 else 0)+C*ξ^2*A n d

namespace Truncation
variable {F : Formula W T} (H : F.Truncation)

def probability (ξ : ℝ) (n : ℕ) := W.mean n fun d => if H.good ξ n d then 1 else 0

theorem probabilityRange (ξ : ℝ) (n : ℕ) : H.probability ξ n ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun d _ => mul_nonneg (W.nonnegative n d) (by dsimp only; split <;> norm_num)),?_⟩
  refine le_trans ?_ (F.normalized n).le
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (by dsimp only; split <;> norm_num) (W.nonnegative n d)

theorem meanGap {K ξ : ℝ} (hk : 0 < K) (hx : 0 < ξ) (hx' : ξ ≤ 1) :
    ∀ᶠ n in atTop, W.mean n (F.score n) ≤
        2*(H.cap K*H.probability ξ n + H.C*H.M/K)+H.C*ξ^2*H.M := by
  filter_upwards [H.gap ξ hx hx',H.momentA,H.momentAV] with n hgap ha hav
  have hc := H.cpos
  calc
    _ ≤ 2*(H.cap K*H.probability ξ n +
        H.C*W.mean n (fun d => H.A n d*H.V n d)/K) + H.C*ξ^2*W.mean n (H.A n) := by
      unfold probability WickSystem.mean
      simp only [mul_sum, sum_div, ← sum_add_distrib]
      apply sum_le_sum
      intro d _
      refine (mul_le_mul_of_nonneg_left
        (truncationPoint _ _ _ _ _ _ K _ _ _ (H.capPos K hk).le (H.apos n d)
          (H.vpos n d) hc hk (H.center n d) (H.compact K hk n d) (hgap d))
        (W.nonnegative n d)).trans_eq ?_
      split <;> ring
    _ ≤ _ := by gcongr

theorem chooseCuts (t : ℝ) (ht : 0 < t) :
    ∃ K ξ : ℝ, 0 < K ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 2*(H.C*H.M/K)+H.C*ξ^2*H.M ≤ t := by
  have h := H.cpos
  have m := H.mpos
  let K := 1+4*H.C*H.M/t
  have hk : 0 < K := by unfold K; positivity
  have hk1 : 1 ≤ K := by unfold K; exact le_add_of_nonneg_right (by positivity)
  refine ⟨K,K⁻¹,hk,by positivity,inv_le_one_of_one_le₀ hk1,?_⟩
  have he : t*K = t+4*H.C*H.M := by unfold K; field_simp
  have hi := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hk1)
    (show 0 ≤ H.C*H.M*K⁻¹ by positivity)
  have h' : 4*(H.C*H.M)*K⁻¹ ≤ t := by
    rw [← div_eq_mul_inv,div_le_iff₀ hk]
    linarith
  rw [div_eq_mul_inv]
  linarith only [hi,h',ht]

theorem proportion (hm : 0 < T.margin) :
    ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ H.probability ξ n := by
  have hb := T.positive
  obtain ⟨K,ξ,hk,hx,hx',hc⟩ := H.chooseCuts (T.margin/(4*T.b)) (by positivity)
  have hp := H.capPos K hk
  refine ⟨ξ,T.margin/(8*T.b*H.cap K),hx,hx',by positivity,?_⟩
  filter_upwards [F.signedLower (T.margin/2) (by linarith),H.meanGap hk hx hx'] with n hlo hhi
  apply (div_le_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ (by positivity)] at hc
  linarith only [hc,hlo,mul_le_mul_of_nonneg_left hhi hb.le]

end Truncation
end Formula

/-- Finite Wick master theorem. The outer index can enumerate cutoffs,
partitions and smooth shapes. One finite test is fixed before taking the
arithmetic limit. -/
theorem poissonMaster {τ : Type*} {κ : τ → Type*} [∀ j, Fintype (κ j)]
    {W : ∀ j, WickSystem (κ j) Ω} {T : ∀ j, Test (κ j)}
    {F : ∀ j, Formula (W j) (T j)} (H : ∀ j, (F j).Truncation)
    (l : Filter τ) [l.NeBot] (b B G : ℝ)
    (hb : Tendsto (fun j => (T j).b) l (𝓝 b))
    (hB : Tendsto (fun j => (T j).benefit) l (𝓝 B))
    (hG : Tendsto (fun j => (T j).G) l (𝓝 G))
    (strict : G < b*B) :
    ∃ j, ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ (H j).probability ξ n := by
  obtain ⟨j,hj⟩ := (((hb.mul hB).sub hG).eventually_const_lt (sub_pos.mpr strict)).exists
  exact ⟨j,(H j).proportion hj⟩

end
end PoissonMaster
