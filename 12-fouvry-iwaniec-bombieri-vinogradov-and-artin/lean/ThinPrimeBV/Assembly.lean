import ThinPrimeBV.Levels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.Assembly

/-- A cumulative discrepancy for an arbitrary residue and endpoint. -/
abbrev ErrorTerm := ℕ → ℕ → ℕ → ℕ → ℝ

def mass (e : ErrorTerm) (x Q C : ℕ) (a y : ℕ → ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, (Nat.divisors q).card ^ C * |e x q (a q) (y q)|

/-- Selecting every residue and endpoint independently is equivalent to taking
the two finite maxima separately at each modulus. -/
def Distributed (t : ℚ) (e : ErrorTerm) : Prop :=
  ∀ J C : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∀ Q : ℕ, (Q : ℝ) ≤ (x : ℝ) ^ (t : ℝ) →
    ∀ a y : ℕ → ℕ, (∀ q, y q ≤ x) →
    mass e x Q C a y ≤ K * (x : ℝ) / (Real.log x)^J

theorem add_mass (e f : ErrorTerm) (x Q C : ℕ) (a y : ℕ → ℕ) :
    mass (e+f) x Q C a y ≤ mass e x Q C a y + mass f x Q C a y := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem add_distribution {t : ℚ} {e f : ErrorTerm}
    (he : Distributed t e) (hf : Distributed t f) : Distributed t (e+f) := by
  intro J C
  obtain ⟨K,kh,kx⟩ := he J C
  obtain ⟨L,lh,lx⟩ := hf J C
  refine ⟨K+L, add_nonneg kh lh, ?_⟩
  filter_upwards [kx,lx] with x hx hy
  intro Q hQ a y h
  rw [add_mul,add_div]
  exact (add_mass e f x Q C a y).trans (add_le_add (hx Q hQ a y h) (hy Q hQ a y h))

def subfamily (s : ℕ → ℕ → Prop) [DecidableRel s] (e : ErrorTerm) : ErrorTerm :=
  fun x q a y => if s x q then e x q a y else 0

theorem restrict_distribution {t : ℚ} {e : ErrorTerm} (he : Distributed t e)
    (s : ℕ → ℕ → Prop) [DecidableRel s] : Distributed t (subfamily s e) := by
  intro J C
  obtain ⟨K,kh,kx⟩ := he J C
  refine ⟨K,kh,?_⟩
  filter_upwards [kx] with x hx
  intro Q hQ a y h
  apply le_trans _ (hx Q hQ a y h)
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [subfamily]
  split
  · exact le_rfl
  · simp

def factored (r s : ℕ → ℕ) (x q : ℕ) : Prop :=
  ∃ a ∈ Finset.Icc 1 (r x), ∃ b ∈ Finset.Icc 1 (s x), a*b=q

def form (c d u v : ℕ) : ℕ := c*u^2+d*v^2

/-- The multiplicity accounts for both signs on the second coordinate. -/
noncomputable def count (c d : ℕ) (coordinate : ℕ → ℕ → ℝ)
    (normWeight : ℕ → ℝ) : ErrorTerm :=
  fun x q a y =>
    ∑ u ∈ Finset.Icc 1 y, ∑ v ∈ Finset.range (y+1),
      if form c d u v ≤ y ∧ form c d u v % q = a % q then
        (if v = 0 then 1 else 2) * coordinate x u * normWeight (form c d u v)
      else 0

noncomputable def primeLog (_x u : ℕ) : ℝ := if Nat.Prime u then Real.log u else 0

noncomputable def primeNorm (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0

/-- The rough comparison weight, normalized by the exact finite Euler product. -/
noncomputable def rough (z : ℕ → ℕ) (x u : ℕ) : ℝ :=
  let primes := (Finset.range (z x + 1)).filter Nat.Prime
  if ∀ p ∈ primes, ¬ p ∣ u then (∏ p ∈ primes, (1-(p : ℝ)⁻¹))⁻¹ else 0

/-- Each field describes an analytic input, with both scales kept explicit.
The proxy may be chosen separately at every requested logarithmic accuracy. -/
structure Decomposition (c d : ℕ) (t : ℚ) (main : ErrorTerm) : Prop where
  pieces : ∀ δ : ℚ, 0 < δ → 1/2 + 3*δ + 3*t < 1 →
    (∀ b : ℚ, 0 < b → b ≤ 1/6 → ThinPrimeBV.Levels.Scales t b (1/2)) →
    ∀ J C : ℕ, ∃ (z : ℕ → ℕ) (free lines boundary : ErrorTerm) (K : ℝ),
      0 ≤ K ∧
      count c d primeLog primeNorm - count c d (rough z) primeNorm = free + lines + boundary ∧
      ∀ᶠ x : ℕ in Filter.atTop, ∀ Q : ℕ, (Q : ℝ) ≤ (x : ℝ) ^ (t : ℝ) →
        ∀ a y : ℕ → ℕ, (∀ q, y q ≤ x) →
          let budget := K * (x : ℝ) / (Real.log x)^J
          mass (count c d (rough z) primeNorm - main) x Q C a y ≤ budget ∧
          mass free x Q C a y ≤ budget ∧ mass lines x Q C a y ≤ budget ∧
          mass boundary x Q C a y ≤ budget

theorem conditional_distribution {c d : ℕ} {t : ℚ} {main : ErrorTerm}
    (ht : t < 1/6) (analytic : Decomposition c d t main) :
    Distributed t (count c d primeLog primeNorm - main) := by
  obtain ⟨δ,hp,hd⟩ := (ThinPrimeBV.Levels.strict_level_iff t).mpr ht
  intro J C
  obtain ⟨z,free,lines,bd,K,hK,split,h⟩ :=
    analytic.pieces δ hp hd (fun b hb hle => ThinPrimeBV.Levels.third_split t b ht hb hle) J C
  have e : count c d primeLog primeNorm - main =
      free + lines + bd + (count c d (rough z) primeNorm - main) := by
    rw [← split]
    abel
  refine ⟨4*K, by positivity, ?_⟩
  filter_upwards [h] with x hx
  intro Q hQ a y hy
  obtain ⟨hm,hf,hl,hb⟩ := hx Q hQ a y hy
  rw [e]
  have h₁ := (add_mass free lines x Q C a y).trans (add_le_add hf hl)
  have h₂ := (add_mass (free+lines) bd x Q C a y).trans (add_le_add h₁ hb)
  apply (add_mass _ _ x Q C a y).trans
  apply (add_le_add h₂ hm).trans
  exact le_of_eq (by ring)

theorem conditional_factored {c d : ℕ} {t : ℚ} {main : ErrorTerm}
    (ht : t < 1/6) (analytic : Decomposition c d t main) (r s : ℕ → ℕ)
    [DecidableRel (factored r s)] :
    Distributed t (subfamily (factored r s) (count c d primeLog primeNorm - main)) :=
  restrict_distribution (conditional_distribution ht analytic) _

theorem three_term_identity {R : Type} [CommRing R] (m oneSeq l : R) :
    l*(1-(1-m*oneSeq)^3) =
    3*m*(oneSeq*l)-3*m^2*oneSeq*(oneSeq*l)+m^3*oneSeq^2*(oneSeq*l) := by ring

theorem free_length (a b r : ℚ) (hr : 0 < r) (hb : 0 < b) (ha : r*b < a) :
    1 < a/(r*b) := (one_lt_div (mul_pos hr hb)).mpr ha

theorem row_conservation (a b r : ℚ) (hr : r ≠ 0) (hb : b ≠ 0) :
    r*a*b^3*(a/(r*b))=a^2*b^2 := by
  field_simp

theorem shift (x y u v k q : ℤ) :
    (x-k*q*v)*u+(y+k*q*u)*v=x*u+y*v ∧
    (x-k*q*v)^2+(y+k*q*u)^2 ≡ x^2+y^2 [ZMOD q] := by
  constructor
  · ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨2*k*(x*v-y*u)-k^2*q*(u^2+v^2),?_⟩
    ring

theorem diagonal_norm (c d u v x y : ℤ) :
    (c*u^2+d*v^2)*(x^2+c*d*y^2) =
      c*(u*x-d*v*y)^2 + d*(v*x+c*u*y)^2 := by ring

theorem energy_absorption (v e w : ℝ) (h : v ≤ e+w) (h' : 2*w ≤ v+e) :
    v ≤ 3*e := by linarith

end ThinPrimeBV.Assembly
