import PoissonMaster.MultiplicativeTransfer
import PoissonMaster.ReflectionBudget
import PoissonMaster.MultiPacket.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace PoissonMaster.MultiPacket
open Finset Filter Topology
noncomputable section

inductive Trial where
  | mixed
  | single
  | coupled

namespace Trial
def data (t : Trial) : ℚ × ℚ × ℚ × ℚ :=
  match t with
  | .mixed => (Mixed.width,Mixed.margin,Mixed.L,Mixed.M)
  | .single => (Even.width,Even.margin,Even.L,Even.M)
  | .coupled => (Coupled.width,Coupled.margin,Coupled.L,Coupled.M)

theorem positive (t : Trial) :
    0 < t.data.2.1 + t.data.1*(2*t.data.2.2.1-t.data.2.2.2)/2 := by
  cases t
  · exact gains.1
  · exact gains.2.1
  · exact gains.2.2
end Trial

variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {W : WickSystem ι Ω} {T : Test ι} {F : Formula W T}
    {α μ : Type} [Fintype α] [Fintype μ]

/-- Rows and their reversals live on the same samples as the two original profiles. -/
structure Packet (P : SOS.Profiles W α) (μ : Type) where
  z : μ → ℝ
  forward : ∀ n, Ω n → μ → α → ℝ
  reverse : ∀ n, Ω n → μ → α → ℝ

namespace Packet
variable {P : SOS.Profiles W α} (A : Packet P μ)

def row (n : ℕ) (d : Ω n) (i : α) := P.a n d i - W.sign n d * P.b n d i

def cross (n : ℕ) := W.mean n fun d =>
  ∑ i, A.z i * Completion.form P.p (row (P:=P) n d)
    (Matrix.diff (A.forward n d) (A.reverse n d) i)

def square (n : ℕ) := W.mean n fun d =>
  ∑ i, A.z i * ∑ j, A.z j * Matrix.gram P.p (A.forward n d) (A.reverse n d) i j

omit [Fintype ι] in
theorem saving (n : ℕ) :
    P.represented n ≤ (P.charge n - 2*A.cross n + A.square n)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  unfold SOS.Profiles.represented SOS.Profiles.charge cross square WickSystem.mean
  rw [sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  have h := Matrix.gain P.p (row (P:=P) n d) A.z (A.forward n d) (A.reverse n d) P.pos
  have e : Completion.form P.p (row (P:=P) n d) (row (P:=P) n d) =
      SOS.Completion.form P.p (P.a n d) (P.a n d) +
      SOS.Completion.form P.p (P.b n d) (P.b n d) -
      2*W.sign n d * SOS.Completion.form P.p (P.a n d) (P.b n d) := by
    simp only [Completion.form,Completion.ev,SOS.Completion.form,SOS.Completion.ev,row,
      mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination P.p i*(P.b n d i)^2 * P.involution n d
  rw [e] at h
  linarith only [mul_le_mul_of_nonneg_left h (W.nonnegative n d)]

/-- Both transfer limits use full unsymmetrized sums, including both
orientations of every off-diagonal entry. -/
theorem transfer (t : Trial) (H : F.Truncation) (C : ℝ)
    (slope : T.slope = -(1/2)) (hb : T.b = (t.data.1:ℝ))
    (base : (t.data.2.1:ℝ) ≤ T.b*(T.k*(∑ i, T.v i^2)+2*T.E-C/2)-T.G)
    (hc : Tendsto P.charge atTop (𝓝 (2*C)))
    (hl : Tendsto A.cross atTop (𝓝 (2*(t.data.2.2.1:ℝ))))
    (hm : Tendsto A.square atTop (𝓝 (2*(t.data.2.2.2:ℝ))))
    (reconstruct : Tendsto (fun n => W.signed T.v T.v n - P.represented n) atTop (𝓝 0)) :
    ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ H.probability ξ n := by
  let S := (t.data.2.1:ℝ)+T.b*(2*(t.data.2.2.1:ℝ)-t.data.2.2.2)/2
  have hs : 0 < S := by unfold S; rw [hb]; exact_mod_cast t.positive
  have lim := F.unsignedLimit.sub (((((hc.sub (hl.const_mul 2)).add hm).div_const 2).add
    reconstruct).const_mul (T.b/2))
  have ev := lim.eventually_const_lt
    (show S/2 < T.b*(T.k*(∑ i, T.v i^2)+2*T.E)-T.G -
      T.b/2*((2*C-2*(2*(t.data.2.2.1:ℝ))+2*t.data.2.2.2)/2+0) by
        unfold S at hs ⊢; linarith only [hs,base])
  have bp := T.positive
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

end Packet

namespace Gaussian

theorem obstruction_even :
    2*(1+7/10)/(Grid.p+2)-Grid.loss*Grid.p*(1+Grid.p) > 1352697184152/10^12 ∧
    (1352697184152/10^12:ℚ) > (1+2*(10/7))/(2*(10/7)) := by decide +kernel

theorem obstruction_mixed :
    223521113756/10^12 ≤ cost ∧ cost < 223521113757/10^12 ∧
    (2*(4163/10000)/(1+2*(4163/10000))-1/10^10)*(U-cost)-G > 75437444/10^12 :=
  by decide +kernel

end Gaussian
end
end PoissonMaster.MultiPacket
