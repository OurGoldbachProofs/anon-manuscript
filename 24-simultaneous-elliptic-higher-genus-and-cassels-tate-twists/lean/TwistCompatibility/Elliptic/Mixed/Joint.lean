import TwistCompatibility.Elliptic.Mixed.Proportion

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed
open Module LinearMap Submodule
open scoped Classical

variable {U P : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    {B S : Submodule F U} {split : Bool}

/-- At a split place, vanishing of the localization is tested by a
quadratic residue sign on either of the two prime ideals. -/
def reads (L : Localization B S P split) (φ : Dual F B) :=
  ∀ x : B, L.unit x = 0 ↔ φ x = 0

omit [FiniteDimensional F P] in
theorem reads_zero {L : Localization B S P split} {φ : Dual F B}
    (hr : reads L φ) : ell L = 0 ↔ φ = 0 := by
  rw [ell,Submodule.finrank_eq_zero]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply (hr x).mp
    have hm : L.unit x ∈ B.map L.unit := ⟨x,x.property,rfl⟩
    rw [h,mem_bot] at hm
    exact hm
  rintro rfl
  rw [eq_bot_iff]
  rintro _ ⟨x,hx,rfl⟩
  exact (hr ⟨x,hx⟩).mpr rfl

theorem forced_negative {L : Localization B S P split} {φ : Dual F B}
    {B₀ : Submodule F B} (hn : φ.domRestrict B₀ ≠ 0) (hr : reads L φ) :
    split = true ∧ ell L = 1 ∧ excess L = 0 ∧ s S = finrank F B - 1 := by
  have he : ell L ≠ 0 := fun h => hn (by rw [(reads_zero hr).mp h]; rfl)
  have ht := local_bound L
  have hm := dimension L
  cases split <;> simp at * <;> omega

variable {B₀ C : Submodule F B}

omit [FiniteDimensional F P] in
theorem zero_indicator {L : Localization B S P true} {φ : Dual F B}
    [Fintype C] (hc : IsCompl B₀ C) (hr : reads L φ) (h₀ : φ.domRestrict B₀ = 0) :
    (if ell L = 0 then (1:ℚ) else 0) =
      (2^h B₀ : ℚ)⁻¹ * ∑ x : C, sign φ x := by
  rw [← ell_average hc φ h₀]
  simp only [reads_zero hr,Submodule.finrank_eq_zero,range_eq_bot]

theorem fraction_equiv {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (p : ι → Prop) (q : κ → Prop) (he : ∀ i, p i ↔ q (e i)) :
    fraction p = fraction q := by
  rw [fraction,fraction,Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun i => by simp only [he])

/-- All extensions of the fixed old character. -/
abbrev Fiber (ρ : Dual F B₀) := {φ : Dual F B // φ.domRestrict B₀ = ρ}

theorem fiber_card (ρ : Dual F B₀) : Nat.card (Fiber ρ) = 2^h B₀ := by
  obtain ⟨C,hc⟩ := B₀.exists_isCompl
  let : Finite (Dual F C) := Module.finite_of_finite F
  let : Fintype (Dual F C) := Fintype.ofFinite _
  rw [← Nat.card_congr (extensions hc ρ),Nat.card_eq_fintype_card,dual_count hc]

/-- The exact joint success rate among extensions, in terms of dimensions
of the actual Selmer spaces S(φ). Parity is supplied independently. -/
theorem exact_joint (ρ : Dual F B₀) [Fintype (Fiber ρ)] (s₁ r₁ w r : ℕ)
    (spaces : Fiber ρ → Submodule F U)
    (L : ∀ φ, Localization B (spaces φ) P split)
    (hloc : split = true → ∀ φ, reads (L φ) φ.val)
    (hr : r ≤ 1) (hw : ∀ φ, s (spaces φ) % 2 = w) :
    fraction (fun φ => s₁ = r₁ ∧ s (spaces φ) = r) =
      (if s₁ = r₁ then 1 else 0) * proportion (finrank F B) (h B₀) w r split (ρ ≠ 0) := by
  obtain ⟨C,hc⟩ := B₀.exists_isCompl
  let : Finite (Dual F C) := Module.finite_of_finite F
  let : Fintype (Dual F C) := Fintype.ofFinite _
  rw [← joint hc ρ]
  symm
  apply fraction_equiv (extensions hc ρ)
  intro ψ
  apply and_congr_right
  intro _
  let φ := extensions hc ρ ψ
  exact (test_equivalence (L φ) φ.val (fun hs => reads_zero (hloc hs φ)) hr (hw φ)).symm

end TwistCompatibility.Elliptic.Mixed
