import TwistCompatibility.Elliptic.Analytic.SplitMoments

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

open Mixed Module

variable {V : Type} [AddCommGroup V] [Module F V] {B₀ : Submodule F V}
    {S : Finset ℕ} {X C A : ℝ} {N : ℕ}

def splitAt (hs : OddSupport S) (δ : Label S →* ℤˣ) (q : ℕ) : Prop :=
  ∃ b : Label S, matchesClass hs b q ∧ δ b = 1

/-- In the varying case the section signs are summed on the split primes
before imposing the prescribed label. No bound on a joint success set is assumed. -/
def extraMoments (hs : OddSupport S) (a : Label S) (z : Targets) (ρ : Dual F B₀)
    (φ : ℕ → Dual F V) (X E : ℝ) : Prop :=
  varying z ρ → ∃ (W : Submodule F V) (δ : Label S →* ℤˣ), IsCompl B₀ W ∧ δ a = 1 ∧
    SignEstimate hs (splitAt hs δ) φ W X E

/-- This condition is algebraic. It asks only for the values on split
primes, and there it allows non-real characters on the full unit group. -/
def characterSections (hs : OddSupport S) (a : Label S) (z : Targets) (ρ : Dual F B₀)
    (φ : ℕ → Dual F V) : Prop :=
  varying z ρ → ∃ (W : Submodule F V) (δ : Label S →* ℤˣ), IsCompl B₀ W ∧ δ a = 1 ∧
    ∀ x : W, x ≠ 0 → ∃ χ : DirichletCharacter ℂ (modulus S), χ ^ 2 ≠ 1 ∧
      ∀ q : ℕ, q.Prime → splitAt hs δ q → χ q = (Mixed.sign (φ q) x : ℂ)

theorem nonprincipal_product (hs : OddSupport S) (ψ : Spectrum S)
    {χ : DirichletCharacter ℂ (modulus S)} (ht : χ ^ 2 ≠ 1) :
    liftChar hs ψ * χ ≠ 1 := by
  have h : (liftChar hs ψ) ^ 2 = 1 := by
    apply MulChar.ext
    intro u
    rw [sq, MulChar.mul_apply, liftChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulChar.one_apply_coe, ← sq, ← Units.val_pow_eq_pow_val, ← map_pow, label_square,
      map_one, Units.val_one]
  intro he
  apply ht
  rw [← inv_eq_of_mul_eq_one_right he, inv_pow, h, inv_one]

def complexLabel (δ : Label S →* ℤˣ) : Spectrum S :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp δ

theorem split_product (hs : OddSupport S) (ψ : Spectrum S) (δ : Label S →* ℤˣ)
    (χ : DirichletCharacter ℂ (modulus S)) (q : ℕ) :
    (if splitAt hs δ q then liftChar hs ψ q * χ q else 0) =
      ((liftChar hs ψ * χ) q + (liftChar hs (ψ * complexLabel δ) * χ) q) / 2 := by
  by_cases h : IsUnit (q : ZMod (modulus S))
  · let u := h.unit
    have hu : (u : ZMod (modulus S)) = q := h.unit_spec
    have hd : splitAt hs δ q ↔ δ (readLabel hs u) = 1 := by
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
        rwa [show u = v from Units.ext (hu.trans hv.symm)]
      exact fun he => ⟨_, ⟨u, hu, rfl⟩, he⟩
    rw [if_congr hd rfl rfl, MulChar.mul_apply, MulChar.mul_apply, ← hu,
      liftChar, liftChar, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MonoidHom.comp_apply, MonoidHom.mul_apply, Units.val_mul]
    have eq : (complexLabel δ (readLabel hs u) : ℂ) = ((δ (readLabel hs u) : ℤ) : ℂ) := rfl
    rw [eq]
    rcases Int.units_eq_one_or (δ (readLabel hs u)) with he | he <;> rw [he] <;> norm_num
  simp [MulChar.map_nonunit _ h]

/-- The split restriction is an average of two nonprincipal Dirichlet
characters. Its error costs just one copy of the original bound. -/
theorem character_moments (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F V)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (h : characterSections hs a z ρ φ) :
    extraMoments hs a z ρ φ X (16 * C * scale N X) := by
  intro hv
  obtain ⟨W, δ, hc, hδ, hχ⟩ := h hv
  refine ⟨W, δ, hc, hδ, ?_⟩
  intro x hx' ψ
  obtain ⟨χ, ht, hval⟩ := hχ x hx'
  let f := fun η : Spectrum S => testSum X (fun q => (liftChar hs η * χ) q)
  have hn : 1 ≤ modulus S := Nat.mul_pos (by decide : 0 < 8) (support_positive hs)
  have hf (η : Spectrum S) : ‖f η‖ ≤ 16 * C * scale N X := by
    have hl := H.2 _ hn (liftChar hs η * χ) X hx
    rw [ite_eq_right (nonprincipal_product hs η ht), sub_zero] at hl
    refine hl.trans ?_
    rw [show 16 * C * scale N X = C * (16 * scale N X) by ring]
    exact mul_le_mul_of_nonneg_left (scale_compare hn (Nat.mul_le_mul_left _ hN) hx) H.1
  have he : testSum X (fun q => liftChar hs ψ q * (splitSign (splitAt hs δ) φ x q : ℂ)) =
      (f ψ + f (ψ * complexLabel δ)) / 2 := by
    unfold f testSum
    rw [← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro q hq
    rw [← add_mul, ← div_mul_eq_mul_div, ← split_product]
    by_cases hd : splitAt hs δ q
    · simp [splitSign, hx', hd, hval q ((mem_window (by linarith)).mp hq).1 hd]
    simp [splitSign, hx', hd]
  rw [he, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans ((add_le_add (hf _) (hf _)).trans (by right; ring))

theorem weight_congr {P Q : ℕ → Prop} (h : ∀ q ∈ window X, P q ↔ Q q) :
    logWeight X P = logWeight X Q := by
  apply sum_congr rfl
  exact fun q hq => if_congr (h q hq) rfl rfl

theorem rate_range (z : Targets) (ρ : Dual F B₀) : 0 ≤ rate z ρ ∧ rate z ρ ≤ 1 := by
  constructor
  · rcases rate_half z ρ with h | h <;> linarith
  unfold rate proportion
  split_ifs <;> norm_num

variable [FiniteDimensional F V]

theorem centered_joint (hs : OddSupport S) (a : Label S) (z : Targets) (ρ : Dual F B₀)
    (φ : ℕ → Dual F V) (hr : consistent hs a z ρ φ X)
    {E : ℝ} (he : 0 ≤ E) (hk : extraMoments hs a z ρ φ X E) :
    |logWeight X (jointClass hs a z φ) -
      logWeight X (matchesClass hs a) * (rate z ρ : ℝ)| ≤ E := by
  rcases rate_cases z ρ with ⟨h₀, _⟩ | ⟨h₁, h₁'⟩ | ⟨hv, hf, hg⟩
  · have hz : logWeight X (jointClass hs a z φ) = 0 := by
      rw [logWeight, ← sum_filter, joint_empty hs a z ρ φ hr h₀, sum_empty]
    simpa [hz, h₀] using he
  · have hw : logWeight X (jointClass hs a z φ) = logWeight X (matchesClass hs a) := by
      apply weight_congr
      intro q hq
      exact ⟨fun h => h.1, fun hm => ⟨hm, h₁' (φ q) (hr q hq hm)⟩⟩
    simpa [hw, h₁] using he
  obtain ⟨W, δ, hc, hδ, ha⟩ := hk hv
  let : Finite W := Module.finite_of_finite F
  let : Fintype W := Fintype.ofFinite _
  have hw : logWeight X (jointClass hs a z φ) =
      logWeight X (fun q => matchesClass hs a q ∧ φ q ≠ 0) :=
    weight_congr fun q _ => and_congr_right (fun _ => hg (φ q))
  rw [hw, hf]
  push_cast
  exact split_error hc hs a _ φ
    (fun q hq hm => (hr q hq hm hv.2.2.1).trans hv.2.2.2.2.1)
    (fun _ _ hm => ⟨a, hm, hδ⟩) he ha

/-- The coefficient is exactly the full-curve indicator times the
single-torsion proportion. The second analytic input is only used on varying fibers. -/
theorem mixed_estimate (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F V)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (ha : 0 ≤ A) (hk : extraMoments hs a z ρ φ X (A * scale N X)) :
    |logWeight X (jointClass hs a z φ) - X / (4 * 2 ^ S.card) * (rate z ρ : ℝ)| ≤
      (16 * C + A) * scale N X := by
  have hj := centered_joint hs a z ρ φ hr (mul_nonneg ha (scale_nonneg _ _)) hk
  have hp : 0 ≤ (rate z ρ : ℝ) := by exact_mod_cast (rate_range z ρ).1
  have hu : (rate z ρ : ℝ) ≤ 1 := by exact_mod_cast (rate_range z ρ).2
  have hw := oldClass H hs a hN hx
  apply le_trans (abs_sub_le _ (logWeight X (matchesClass hs a) * (rate z ρ : ℝ)) _)
  rw [add_mul, add_comm (16 * C * _), ← sub_mul, abs_mul, abs_of_nonneg hp]
  exact add_le_add hj ((mul_le_of_le_one_right (abs_nonneg _) hu).trans hw)

/-- No estimate beyond the displayed Dirichlet hypothesis in every constant case. -/
theorem mixed_constant (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F V)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (hc : ¬ varying z ρ) :
    |logWeight X (jointClass hs a z φ) - X / (4 * 2 ^ S.card) * (rate z ρ : ℝ)| ≤
      16 * C * scale N X := by
  simpa only [add_zero] using mixed_estimate H hs a z ρ φ hN hx hr le_rfl
    (fun hv => False.elim (hc hv))

theorem mixed_lower (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F V)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (ha : 0 ≤ A) (hk : extraMoments hs a z ρ φ X (A * scale N X))
    (hlarge : budget (16 * C + A) S.card N X ≤ X) (hp : 0 < rate z ρ) :
    X / (16 * 2 ^ S.card) ≤ logWeight X (jointClass hs a z φ) := by
  have hh : (1 : ℝ)/2 ≤ rate z ρ := by
    have h := (Rat.cast_le (K := ℝ)).mpr ((rate_half z ρ).resolve_left hp.ne')
    norm_num at h
    exact h
  exact mass_lower (add_nonneg (mul_nonneg (by norm_num) H.1) ha) hh hlarge
    (mixed_estimate H hs a z ρ φ hN hx hr ha hk)

theorem mixed_reachable (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F V)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (ha : 0 ≤ A) (hk : extraMoments hs a z ρ φ X (A * scale N X))
    (hlarge : budget (16 * C + A) S.card N X ≤ X) :
    0 < rate z ρ ↔ ∃ q ∈ window X, jointClass hs a z φ q := by
  constructor
  · intro hp
    have hw := mixed_lower H hs a z ρ φ hN hx hr ha hk hlarge hp
    have hpos : 0 < X := by linarith
    obtain ⟨q, hq, hl, hu, hj⟩ := prime_of_mass hx (lt_of_lt_of_le (by positivity) hw)
    exact ⟨q, (mem_window hpos.le).mpr ⟨hq, hl, hu⟩, hj⟩
  rintro ⟨q, hq, hm, hp⟩
  exact success_positive z (hr q hq hm) hp

end TwistCompatibility.Elliptic.Analytic
