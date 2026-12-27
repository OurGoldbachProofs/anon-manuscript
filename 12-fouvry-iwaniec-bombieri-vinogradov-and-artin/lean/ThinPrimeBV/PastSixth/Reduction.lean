import ThinPrimeBV.PastSixth.Levels
import ThinPrimeBV.PastSixth.Factorization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.PastSixth.Reduction

abbrev Error := ℕ → ℕ → ℕ → ℕ → ℝ
abbrev Family := ℕ → ℕ → Prop

/-- Weight one for a prime coordinate and half the representation multiplicity
is one choice of the two local weights. -/
noncomputable def diagonal (c d : ℕ) (w : ℕ → ℕ → ℝ)
    (density : ℕ → ℕ → ℝ) (area : ℕ → ℝ) : Error :=
  fun x q a y =>
    (∑ u ∈ Finset.Icc 1 x, ∑ v ∈ Finset.Icc (-(x : ℤ)) (x : ℤ),
      let n := c*u^2 + d*v.natAbs^2
      if n ≤ y ∧ n % q = a % q then w u n else 0) - density q a * area y

def regular (t : ℚ) : Family :=
  fun x q => q ∈ Finset.Icc 1 x ∧ (q : ℝ) ≤ (x : ℝ)^(t : ℝ)

def divisible (t : ℚ) : Family :=
  fun x q => regular t x q ∧
    Factorization.AllSplits q ((x : ℝ)^(t : ℝ))

noncomputable def variation (e : Error) (P : Family) (C x : ℕ) (a y : ℕ → ℕ) : ℝ :=
  by
    classical
    exact ∑ q ∈ (Finset.Icc 1 x).filter (P x),
      (q.divisors.card : ℝ)^C * |e x q (a q) (y q)|

def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℕ in Filter.atTop,
    f x ≤ K * x / (Real.log x)^J

def BV (e : Error) (P : Family) (common : Bool) : Prop :=
  ∀ C J : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∀ a y : ℕ → ℕ, (∀ q, y q ≤ x) → (common = true → ∀ q, a q = a 1) →
    variation e P C x a y ≤ K*x/(Real.log x)^J

theorem rapid_add {f g : ℕ → ℝ} (hf : Rapid f) (hg : Rapid g) : Rapid (f+g) := by
  intro J
  obtain ⟨K,hK,F⟩ := hf J
  obtain ⟨H,hH,G⟩ := hg J
  refine ⟨K+H,add_nonneg hK hH,?_⟩
  filter_upwards [F,G] with x f₁ g₁
  rw [Pi.add_apply,add_mul,add_div]
  exact add_le_add f₁ g₁

/-- Absolute sums of the model and free-divisor errors, and a uniform envelope
for the remaining short norm blocks including their partition costs. -/
structure Pieces where
  model : ℕ → ℝ
  free : ℕ → ℝ
  line : ℚ → ℕ → ℝ
  bound : ℕ → ℝ

structure Decomposition (e : Error) (P : Family) (common : Bool)
    (C : ℕ) (t δ : ℚ) (z : Pieces) : Prop where
  model : ∀ a : ℚ, 0 < a → 3*t+a < 1 → 2*t+(1+a)/2 < 1 → Rapid z.model
  gram : 1/2+3*δ+5*t/4 < 3/4 → Rapid z.free
  saved : Rapid z.bound
  split : ∀ᶠ x : ℕ in Filter.atTop, ∀ a y : ℕ → ℕ, (∀ q, y q ≤ x) →
    (common = true → ∀ q, a q = a 1) →
    ∃ b : ℚ, δ ≤ b ∧ b ≤ 1/3 ∧
      variation e P C x a y ≤ z.model x + z.free x + z.line b x

structure LineEstimates (t δ : ℚ) (z : Pieces) : Prop where
  short : ∀ᶠ x : ℕ in Filter.atTop, ∀ b : ℚ, δ ≤ b → b ≤ 1/3 →
    b+2*t < 1/2 → z.line b x ≤ z.bound x
  middle : ∀ᶠ x : ℕ in Filter.atTop, ∀ b : ℚ, δ ≤ b → b ≤ 1/3 →
    t < b → b ≤ 3*t/2 → 3*t < 1/2 → z.line b x ≤ z.bound x
  long : ∀ᶠ x : ℕ in Filter.atTop, ∀ b : ℚ, δ ≤ b → b ≤ 1/3 →
    3*t/2 < b → b+t < 1/2 → z.line b x ≤ z.bound x

structure SplitEstimates (t δ : ℚ) (z : Pieces) : Prop where
  projection : ∀ᶠ x : ℕ in Filter.atTop, ∀ b : ℚ, δ ≤ b → b ≤ 1/3 →
    (∃ r : ℚ, Levels.Window t b r ∧ 3*r/2 < b ∧ b+2*t-r < 1/2) →
    z.line b x ≤ z.bound x
  conic : ∀ᶠ x : ℕ in Filter.atTop, ∀ b : ℚ, δ ≤ b → b ≤ 1/3 →
    (∃ r : ℚ, Levels.Window t b r ∧ 3*r/2 < b ∧ 3*t-3*r/2 < b) →
    z.line b x ≤ z.bound x

theorem assemble {e : Error} {P : Family} {common : Bool} {t : ℚ} (ht : t < 1/5)
    (inputs : ∀ (C : ℕ) (δ : ℚ), 0 < δ → δ < 1/3 →
      ∃ z : Pieces, Decomposition e P common C t δ z ∧
        ∀ᶠ x : ℕ in Filter.atTop, ∀ b : ℚ, δ ≤ b → b ≤ 1/3 → z.line b x ≤ z.bound x) :
    BV e P common := by
  intro C J
  obtain ⟨δ,hδ,h₀,hg⟩ := Levels.gram_cut t ht
  obtain ⟨a,ha,h₁,h₂⟩ := Levels.angular_cut t (by linarith)
  obtain ⟨z,d,lines⟩ := inputs C δ hδ h₀
  obtain ⟨K,hK,F⟩ := rapid_add (rapid_add (d.model a ha h₁ h₂) (d.gram hg)) d.saved J
  refine ⟨K,hK,?_⟩
  filter_upwards [d.split,lines,F] with x split line h
  intro a' y hy hc
  obtain ⟨b,hb,hu,le⟩ := split a' y hy hc
  exact le.trans ((add_le_add_right (line b hb hu) _).trans h)

theorem uniform {e : Error} {t : ℚ} (ht : t < 1/6)
    (inputs : ∀ (C : ℕ) (δ : ℚ), 0 < δ → δ < 1/3 →
      ∃ z : Pieces, Decomposition e (regular t) false C t δ z ∧ LineEstimates t δ z) :
    BV e (regular t) false := by
  apply assemble (t := t) (by linarith)
  intro C δ h g
  obtain ⟨z,d,l⟩ := inputs C δ h g
  refine ⟨z,d,?_⟩
  filter_upwards [l.short,l.middle,l.long] with x s m k
  intro b hb hu
  obtain ⟨p,q⟩ := Levels.uniform_cover t b ht hu
  rcases q with i | ⟨i,j,n⟩ | i
  · exact s b hb hu i
  · exact m b hb hu i j n
  exact k b hb hu i p

theorem factored {e : Error} {t : ℚ} (hl : 1/6 ≤ t) (ht : t < 7/36)
    (inputs : ∀ (C : ℕ) (δ : ℚ), 0 < δ → δ < 1/3 →
      ∃ z : Pieces, Decomposition e (divisible t) true C t δ z ∧ SplitEstimates t δ z) :
    BV e (divisible t) true := by
  apply assemble (t := t) (by linarith)
  intro C δ h g
  obtain ⟨z,d,l⟩ := inputs C δ h g
  refine ⟨z,d,?_⟩
  filter_upwards [l.projection,l.conic] with x p k
  intro b hb hu
  obtain ⟨r,w,v⟩ := Levels.adaptive_split hl ht (h.trans_le hb) hu
  rcases w.residual with h₁ | h₂
  · exact p b hb hu ⟨r,w,v,h₁⟩
  exact k b hb hu ⟨r,w,v,h₂⟩

end ThinPrimeBV.PastSixth.Reduction
