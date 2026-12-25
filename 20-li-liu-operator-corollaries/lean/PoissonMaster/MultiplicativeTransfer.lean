import PoissonMaster.MasterTheorem
import PoissonMaster.SignCompletion
import PoissonMaster.SignResults

/-! From a joint finite factorization on the original sample space to
a corrected master inequality. All limits concern explicit unsigned
quadratics, plus the signed reconstruction error. -/
namespace PoissonMaster.SOS
open Completion Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
variable {W : WickSystem ι Ω} {T : Test ι} {F : Formula W T}

structure Profiles (W : WickSystem ι Ω) (α : Type) where
  p : α → ℝ
  pos : ∀ i, 0 ≤ p i
  f : α → ℝ
  g : α → ℝ
  disjoint : ∀ i, f i * g i = 0
  a : ∀ n, Ω n → α → ℝ
  b : ∀ n, Ω n → α → ℝ
  X : ∀ n, Ω n → ℝ
  involution : ∀ n d, (W.sign n d)^2 = 1

variable {α : Type} [Fintype α]

namespace Profiles
variable (P : Profiles W α)

def charge (n : ℕ) := W.mean n fun d =>
  form P.p (P.a n d) (P.a n d) + form P.p (P.b n d) (P.b n d)

def cross (n : ℕ) := W.mean n fun d =>
  P.X n d * (rows P.p P.f (P.a n d)*rows P.p P.g (P.a n d) -
    rows P.p P.f (P.b n d)*rows P.p P.g (P.b n d))

def square (n : ℕ) := W.mean n fun d =>
  (P.X n d)^2 * (form P.p P.f P.f*(rows P.p P.g (P.a n d))^2 +
    form P.p P.g P.g*(rows P.p P.f (P.b n d))^2)

def represented (n : ℕ) := W.mean n fun d => W.sign n d*form P.p (P.a n d) (P.b n d)

omit [Fintype ι] in
theorem improvement (z : ℝ) (n : ℕ) :
    2*P.represented n + 2*z*P.cross n ≤ P.charge n + z^2*P.square n := by
  unfold represented cross charge square WickSystem.mean
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  have h := completed P.p (P.a n d) (P.b n d)
    (fun i => P.f i * P.X n d * rows P.p P.g (P.a n d) +
      W.sign n d * P.g i * P.X n d * rows P.p P.f (P.b n d)) _ z P.pos (P.involution n d)
  have e := Completion.insert P.p (P.a n d) (P.b n d) P.f P.g _ (P.X n d)
    (P.involution n d) P.disjoint
  rw [e.1,e.2] at h
  linarith only [mul_le_mul_of_nonneg_left h (W.nonnegative n d)]

def limitCharge (z : ℝ) (n : ℕ) :=
  (P.charge n + z^2*P.square n - 2*z*P.cross n)/2

omit [Fintype ι] in
theorem saving (z : ℝ) (n : ℕ) : P.represented n ≤ P.limitCharge z n := by
  unfold limitCharge
  linarith only [P.improvement z n]

theorem transfer (H : F.Truncation) (z C L M : ℝ) (slope : T.slope = -(1/2))
    (hc : Tendsto P.charge atTop (𝓝 (2*C)))
    (hl : Tendsto P.cross atTop (𝓝 (2*L)))
    (hm : Tendsto P.square atTop (𝓝 (2*M)))
    (reconstruct : Tendsto (fun n => W.signed T.v T.v n - P.represented n) atTop (𝓝 0))
    (gap : T.G < T.b*(T.k*(∑ i, T.v i^2)+2*T.E-(C-(2*z*L-z^2*M))/2)) :
    ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ H.probability ξ n := by
  let S := T.b*(T.k*(∑ i, T.v i^2)+2*T.E-(C-(2*z*L-z^2*M))/2) - T.G
  have hs : 0 < S := sub_pos.mpr gap
  have lim := F.unsignedLimit.sub ((((hc.add (hm.const_mul (z^2))).sub
    (hl.const_mul (2*z))).div_const 2 |>.add reconstruct).const_mul (T.b/2))
  have ev := lim.eventually_const_lt
    (show S/2 < T.b*(T.k*(∑ i, T.v i^2)+2*T.E)-T.G -
      T.b/2*((2*C+z^2*(2*M)-2*z*(2*L))/2+0) by unfold S; linarith only [gap])
  have hb := T.positive
  obtain ⟨K,ξ,hk,hx,hx',cut⟩ := H.chooseCuts (S/(4*T.b)) (by positivity)
  have hp := H.capPos K hk
  refine ⟨ξ,S/(8*T.b*H.cap K),hx,hx',by positivity,?_⟩
  filter_upwards [ev,H.meanGap hk hx hx'] with n h upper
  have lower : S/2 < T.b * W.mean n (F.score n) := by
    rw [F.expansion,slope]
    have h' := mul_le_mul_of_nonneg_left (P.saving z n) hb.le
    unfold limitCharge at h'
    linarith only [h,h']
  apply (div_le_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ (by positivity)] at cut
  linarith only [cut,lower,mul_le_mul_of_nonneg_left upper hb.le]

end Profiles
end
end PoissonMaster.SOS
