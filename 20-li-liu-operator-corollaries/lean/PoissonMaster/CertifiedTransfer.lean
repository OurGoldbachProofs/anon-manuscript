import PoissonMaster.MultiplicativeTransfer

namespace PoissonMaster.SOS
open Filter Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- All entries are rational and in the units of the corresponding packet.
The base surplus includes any independently certified free rows. -/
structure Trial where
  b : ℚ
  base : ℚ
  scale : ℚ
  L : ℚ
  M : ℚ
  z : ℚ
  saving : ℚ
  hb : 0 < b
  hs : 0 < scale
  lower : saving < 2*z*L-z^2*M
  strict : 0 < base+b/2*(scale*saving)

namespace Trial

theorem wide_base {b U G e : ℚ} (h : G < b*(U+10^16*e/2)) :
    0 < b*U-G + b/2*(10^16*e) := by linarith

def wide : Trial where
  b := Wide.b
  base := Wide.b*Optimized.B-Optimized.G
  scale := 10^16
  L := Wide.L
  M := Wide.M
  z := 5/2
  saving := Wide.saving
  hb := Wide.improved.1
  hs := by norm_num
  lower := by rw [show (2:ℚ)*(5/2) = 5 by norm_num]; exact Wide.charge.2.2.2
  strict := wide_base Wide.improved.2.2.2.2

theorem short_base {b G gain drop e : ℚ}
    (h : 0 < G+b/2*(gain*drop/10^26+10^26*e)) :
    0 < G+b/2*(gain*drop/10^26)+b/2*(10^26*e) := by linarith

theorem short_lower {L M e : ℚ} (h : e < 2/3*L-M/9) :
    e < 2*(1/3)*L-(1/3)^2*M := by linarith

def short : Trial where
  b := Short.b
  base := Short.exactBase+Short.b/2*(Short.gain*(Short.dropRoot:ℚ)/10^26)
  scale := 10^26
  L := Short.L
  M := Short.M
  z := 1/3
  saving := Short.saving
  hb := Short.shortPositive.1
  hs := by norm_num
  lower := short_lower Short.charge.2.2.2
  strict := short_base Short.improved.1

theorem margins (t : Trial) :
    0 < (t.base:ℝ)+t.b/2*((t.scale:ℝ)*(2*(t.z:ℝ)*t.L-(t.z:ℝ)^2*t.M)) := by
  have h := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left t.lower t.hs)
    (half_pos t.hb)
  exact_mod_cast t.strict.trans (add_lt_add_right h t.base)

variable {τ : Type*} {I : τ → Type*} [∀ j, Fintype (I j)]
    {α : τ → Type} [∀ j, Fintype (α j)] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {W : ∀ j, WickSystem (I j) Ω} {T : ∀ j, Test (I j)} {F : ∀ j, Formula (W j) (T j)}

/-- The two-stage transfer only asks for the *uncorrected* surplus limit.
The common-sign completion and the numerical strict inequality are internal. -/
theorem transfer (t : Trial) (H : ∀ j, (F j).Truncation)
    (P : ∀ j, Profiles (W j) (α j)) (C L M : τ → ℝ)
    (slope : ∀ j, (T j).slope = -(1/2))
    (hc : ∀ j, Tendsto (P j).charge atTop (𝓝 (2*C j)))
    (hl : ∀ j, Tendsto (P j).cross atTop (𝓝 (2*L j)))
    (hm : ∀ j, Tendsto (P j).square atTop (𝓝 (2*M j)))
    (recov : ∀ j, Tendsto (fun n => (W j).signed (T j).v (T j).v n -
      (P j).represented n) atTop (𝓝 0))
    (l : Filter τ) [l.NeBot] (hb : Tendsto (fun j => (T j).b) l (𝓝 t.b))
    (hL : Tendsto L l (𝓝 ((t.scale:ℝ)*t.L))) (hM : Tendsto M l (𝓝 ((t.scale:ℝ)*t.M)))
    (hbase : Tendsto (fun j => (T j).b*((T j).k*(∑ i, (T j).v i^2) +
      2*(T j).E-C j/2)-(T j).G) l (𝓝 t.base)) :
    ∃ j, ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ (H j).probability ξ n := by
  have ht := hbase.add ((hb.div_const 2).mul ((hL.const_mul (2*(t.z:ℝ))).sub
    (hM.const_mul ((t.z:ℝ)^2))))
  have hp : 0 < (t.base:ℝ)+t.b/2*(2*(t.z:ℝ)*((t.scale:ℝ)*t.L)-(t.z:ℝ)^2*((t.scale:ℝ)*t.M)) := by
    linarith only [margins t]
  obtain ⟨j,hj⟩ := (ht.eventually_const_lt hp).exists
  refine ⟨j,(P j).transfer (H j) t.z (C j) (L j) (M j) (slope j)
    (hc j) (hl j) (hm j) (recov j) ?_⟩
  linarith only [hj]

end Trial
end
end PoissonMaster.SOS
