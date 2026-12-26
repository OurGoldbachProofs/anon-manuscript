import PoissonMaster.MultiPacket.ReflectionBridge
import PoissonMaster.MultiJump.Main
import PoissonMaster.MultiJump.Proportions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

namespace PoissonMaster.MultiJump
open Finset Filter Topology
noncomputable section

inductive Trial where
  | mixed
  | single
  | coupled

namespace Trial
/-- The four coordinates are the usable bandwidth, margin before the packet,
lower cross moment and upper Gram moment (each moment is halved).
For the two optimized even trials the chosen multiplier gives L = M. -/
def data : Trial → ℚ × ℚ × ℚ × ℚ
  | .mixed => (Mixed.width, Mixed.withGain 0,
      Mixed.Band1.L+Mixed.Band2.L+Mixed.Band3.L, Mixed.Band1.M+Mixed.Band2.M+Mixed.Band3.M)
  | .single => (Even.width, Even.margin-Even.width*Even.saving/2, Even.saving, Even.saving)
  | .coupled => (Coupled.width, Coupled.margin-Coupled.width*Coupled.saving/2,
      Coupled.saving, Coupled.saving)

def threshold : Trial → ℚ
  | .mixed => 418888771606/10^12
  | .single => 1457046943/10^9
  | .coupled => 1350943026/10^9

theorem width (t : Trial) : 0 < t.data.1 ∧ t.data.1 < 2*t.threshold/(1+2*t.threshold) := by
  cases t <;> decide +kernel

theorem previous : threshold .mixed < 41892833/10^8 := by decide +kernel

theorem positive (t : Trial) :
    0 < t.data.2.1 + t.data.1*(2*t.data.2.2.1-t.data.2.2.2)/2 := by
  cases t
  · refine lt_of_lt_of_eq gains.1 ?_
    simp only [data,Mixed.margin,Mixed.withGain,Mixed.saving,
      Mixed.Band1.saving,Mixed.Band2.saving,Mixed.Band3.saving]
    ring
  · refine lt_of_lt_of_eq gains.2.1 ?_
    simp only [data]
    ring
  · refine lt_of_lt_of_eq gains.2.2 ?_
    simp only [data]
    ring
end Trial

variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {W : WickSystem ι Ω} {T : Test ι} {F : Formula W T}
    {α μ : Type} [Fintype α] [Fintype μ]

variable {P : SOS.Profiles W α}

/-- The unsigned moment formula, the old packet square completion and the
new rational margins all concern the same profiles and samples. -/
theorem transfer (A : MultiPacket.Packet P μ) (t : Trial) (H : F.Truncation) (C X Y : ℝ)
    (slope : T.slope = -(1/2)) (hb : T.b = (t.data.1:ℝ))
    (base : (t.data.2.1:ℝ) ≤ T.b*(T.k*(∑ i, T.v i^2)+2*T.E-C/2)-T.G)
    (hc : Tendsto P.charge atTop (𝓝 (2*C)))
    (hl : Tendsto A.cross atTop (𝓝 X)) (hm : Tendsto A.square atTop (𝓝 Y))
    (linear : 2*(t.data.2.2.1:ℝ) ≤ X) (gram : Y ≤ 2*(t.data.2.2.2:ℝ))
    (reconstruct : Tendsto (fun n => W.signed T.v T.v n - P.represented n) atTop (𝓝 0)) :
    ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ H.probability ξ n := by
  let S := (t.data.2.1:ℝ)+T.b*(2*(t.data.2.2.1:ℝ)-t.data.2.2.2)/2
  have hs : 0 < S := by unfold S; rw [hb]; exact_mod_cast t.positive
  have lim := F.unsignedLimit.sub (((((hc.sub (hl.const_mul 2)).add hm).div_const 2).add
    reconstruct).const_mul (T.b/2))
  have bp := T.positive
  have ev := lim.eventually_const_lt
    (show S/2 < T.b*(T.k*(∑ i, T.v i^2)+2*T.E)-T.G - T.b/2*((2*C-2*X+Y)/2+0) by
        unfold S at hs ⊢
        linarith only [hs,base,mul_le_mul_of_nonneg_left linear bp.le,
          mul_le_mul_of_nonneg_left gram bp.le])
  obtain ⟨K,ξ,hk,hx,hx',cut⟩ := H.chooseCuts (S/(4*T.b)) (by positivity)
  have hp := H.capPos K hk
  refine ⟨ξ,S/(8*T.b*H.cap K),hx,hx',by positivity,?_⟩
  filter_upwards [ev,H.meanGap hk hx hx'] with n h upper
  have lower : S/2 < T.b * W.mean n (F.score n) := by
    rw [F.expansion,slope]
    linarith only [h,mul_le_mul_of_nonneg_left (A.saving n) bp.le]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ (by positivity)] at cut
  linarith only [cut,lower,mul_le_mul_of_nonneg_left upper bp.le]

end
end PoissonMaster.MultiJump
