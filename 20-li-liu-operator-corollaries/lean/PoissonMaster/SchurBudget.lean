import PoissonMaster.SchurEdge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

/-- A layer is represented by its constant component c and its centred function g. -/
structure Layer where
  s : ℝ
  c : ℝ
  g : ℝ → ℝ

def Layer.r (p : Layer) := 1-p.s

structure Regular (p : Layer) : Prop where
  range : p.s ∈ Ico (0:ℝ) 1
  lin : IntervalIntegrable p.g volume (-p.r) p.r
  sq : IntervalIntegrable (fun t => p.g t ^ 2) volume (-p.r) p.r
  centred : (∫ t in -p.r..p.r, p.g t) = 0

def mass (p : Layer) := p.r*p.c^2 + energy p.r p.g

theorem mass_eq {p : Layer} (hp : Regular p) :
    mass p = energy p.r (fun t => p.c+p.g t) := by
  have he : (fun t => (p.c+p.g t)^2) = fun t => p.c^2+2*p.c*p.g t+p.g t^2 := by
    ext t; ring
  unfold mass energy
  rw [he, intervalIntegral.integral_add
        (intervalIntegrable_const.add (hp.lin.const_mul _)) hp.sq,
      intervalIntegral.integral_add intervalIntegrable_const (hp.lin.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hp.centred]
  ring

theorem mass_nonneg {p : Layer} (hp : Regular p) : 0 ≤ mass p := by
  rw [mass_eq hp]
  unfold energy
  have hr : 0 < p.r := sub_pos.mpr hp.range.2
  exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
    (by norm_num)

def centreGain (a : ℝ → ℝ) (p : Layer) :=
  (2-(if p.s = 0 then 0 else a p.s)/2) * (p.r*p.c)^2
def parent (p : Layer) := D p.s * p.r^2*p.c^2 + (9/5)*p.r * energy p.r p.g
def child (a : ℝ → ℝ) (p : Layer) := childCharge a p.s p.c p.g
def outgoing (p : Layer) (f : ℝ → Layer) (x : ℝ) :=
  edgeValue p.r p.c (f x).c p.g (f x).g x
def allocation (a : ℝ → ℝ) (p : Layer) (f : ℝ → Layer) (x : ℝ) :=
  x^2/(p.s+x) * child a (f x)

theorem layer_budget (a : ℝ → ℝ) {p : Layer} (hp : Regular p) :
    centreGain a p + parent p + (if p.s = 0 then 0 else child a p) ≤ 879/400 * mass p := by
  by_cases he : p.s = 0
  · have hg : 0 ≤ energy p.r p.g := by
      have hr : 0 < p.r := sub_pos.mpr hp.range.2
      exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
        (by norm_num)
    unfold centreGain parent D mass
    rw [ite_eq_left he, ite_eq_left he]
    rw [show p.r = 1 by unfold Layer.r; simp [he]] at *
    rw [he]
    linarith only [hg]
  · unfold centreGain parent child childCharge D K₀ K₁ mult mass Layer.r
    rw [ite_eq_right he, ite_eq_right he]
    exact le_of_eq (by ring)

structure Transition (a : ℝ → ℝ) (p : Layer) (f : ℝ → Layer) : Prop where
  regular : Regular p
  add : ∀ x ∈ Ioo 0 p.r, (f x).s = p.s + x
  next : ∀ x ∈ Ioo 0 p.r, Regular (f x)
  product : ∀ x ∈ Ioo 0 p.r, IntervalIntegrable
    (fun t => (p.c+transport p.g x t)*((f x).c+(f x).g t)) volume (-(p.r-x)) (p.r-x)
  edgeInt : IntervalIntegrable (outgoing p f) volume 0 p.r
  debitInt : IntervalIntegrable (allocation a p f) volume 0 p.r

theorem transition_bound {a : ℝ → ℝ} {p : Layer} {f : ℝ → Layer}
    (h : Admissible a) (ht : Transition a p f) :
    (∫ x in 0..p.r, outgoing p f x) ≤ parent p + (∫ x in 0..p.r, allocation a p f x) := by
  have hp := ht.regular
  have hr : 0 < p.r := sub_pos.mpr hp.range.2
  obtain ⟨hi,hu⟩ := parent_budget h hp.range.1 hr rfl hp.lin hp.sq hp.centred p.c
  apply le_trans _ (add_le_add hu le_rfl)
  rw [← intervalIntegral.integral_add hi ht.debitInt]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hr.le ht.edgeInt (hi.add ht.debitInt)
  intro x hx
  have hh := ht.next x hx
  have h₁ := hh.lin
  have h₂ := hh.sq
  have h₃ := hh.centred
  have hr' : (f x).r = p.r-x := by unfold Layer.r; rw [ht.add x hx]; ring
  rw [hr'] at h₁ h₂ h₃
  change outgoing p f x ≤ _ + allocation a p f x
  unfold outgoing allocation child
  rw [ht.add x hx]
  exact edge_bound h hp.range.1 rfl hx hp.lin hp.sq h₁ h₂ h₃ p.c (f x).c (ht.product x hx)

/-- The abstract deletion identity is tested on all nonnegative integrable functions
of a layer. Weighting each possible deletion by its jump size divided by the sum
gives unit total mass on every nonempty child. -/
def Deletion {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) (p : ι → Layer)
    (f : ι → ℝ → Layer) : Prop :=
  ∀ ψ : Layer → ℝ, Integrable (fun i => ψ (p i)) μ →
    (∀ᵐ i ∂μ, (p i).s ≠ 0 → 0 ≤ ψ (p i)) →
    (∫ i, (∫ x in 0..(p i).r, x^2/((p i).s+x)*ψ (f i x)) ∂μ) =
      (∫ i, if (p i).s = 0 then 0 else ψ (p i) ∂μ)

theorem deletion_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) (y : ℝ)
    (hy : 0 < y) (he : ∑ i, x i = y) (v : ℝ) :
    ∑ i, (x i/y)*v = v := by rw [← Finset.sum_mul, ← Finset.sum_div, he, div_self hy.ne', one_mul]

theorem child_nonneg {a : ℝ → ℝ} (h : Admissible a) {p : Layer} (hp : Regular p) :
    p.s ≠ 0 → 0 ≤ child a p := by
  have hs := hp.range.1
  have ht := hp.range.2
  have hr : 0 < p.r := sub_pos.mpr ht
  have hg : 0 ≤ energy p.r p.g :=
    div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
      (by norm_num)
  have hk : 0 ≤ K₁ p.s := by unfold K₁; linarith
  have hm := mult_pos hs ht.le
  intro he
  have ha := h.pos p.s ⟨lt_of_le_of_ne hs (Ne.symm he),ht⟩
  unfold child childCharge K₀
  exact add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hs (by linarith))
      (div_nonneg (mul_nonneg hr.le ha.le) (by norm_num))) (mul_nonneg hr.le (sq_nonneg _)))
      (mul_nonneg hk hg)

def G {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) (p : ι → Layer) :=
  ∫ i, mass (p i) ∂μ

def B {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) (a : ℝ → ℝ)
    (p : ι → Layer) (f : ι → ℝ → Layer) :=
  ∫ i, centreGain a (p i) + (∫ x in 0..(p i).r, outgoing (p i) (f i) x) ∂μ

/-- Continuous Schur upper bound under the deletion law for the layer measure. -/
theorem schur_budget {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {a : ℝ → ℝ} {p : ι → Layer} {f : ι → ℝ → Layer}
    (h : Admissible a) (ht : ∀ᵐ i ∂μ, Transition a (p i) (f i))
    (hd : Deletion μ p f)
    (hG : Integrable (fun i => mass (p i)) μ)
    (hB : Integrable (fun i => centreGain a (p i) +
      (∫ x in 0..(p i).r, outgoing (p i) (f i) x)) μ)
    (hin : Integrable (fun i => child a (p i)) μ)
    (hout : Integrable (fun i => ∫ x in 0..(p i).r, allocation a (p i) (f i) x) μ)
    (hz : Integrable (fun i => if (p i).s = 0 then 0 else child a (p i)) μ) :
    B μ a p f ≤ 879/400 * G μ p := by
  have he := hd (child a) hin (ht.mono fun _ hi => child_nonneg h hi.regular)
  have hm := integral_mono_ae ((hB.add hz).sub hout) (hG.const_mul (879/400)) (by
    filter_upwards [ht] with i hi
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [transition_bound h hi,layer_budget a hi.regular])
  have hsum := hB.add hz
  change Integrable (fun i => (centreGain a (p i) + (∫ x in 0..(p i).r, outgoing (p i) (f i) x)) + (if (p i).s = 0 then 0 else child a (p i))) μ at hsum
  simp only [Pi.sub_apply,Pi.add_apply] at hm
  rw [integral_sub hsum hout, integral_add hB hz, integral_const_mul] at hm
  unfold allocation at hm
  rw [he, add_sub_cancel_right] at hm
  exact hm

theorem threshold {b x G B : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hband : b ≤ 2*x/(1+2*x))
    (hG : 0 ≤ G) (hupper : B ≤ 879/400*G) (hstrict : G < b*B) : 200/479 < x := by
  by_contra! hle
  have hbc : b*(879/400) ≤ 1 := by
    have hi : 2*x/(1+2*x) ≤ 400/879 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  exact (not_le.mpr hstrict) (by linarith only [mul_le_mul_of_nonneg_left hupper hb, mul_le_mul_of_nonneg_right hbc hG])

end PoissonMaster.Schur
