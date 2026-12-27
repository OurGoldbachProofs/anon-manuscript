import Conjectures.Erdos.Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget
import HigherDimDynamics.AllDimSuite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-!
Community glue assembly bridging the verified pure-Mathlib theorem
`Conjectures.Erdos.Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget`
directly into `HigherDimDynamics.BoundaryDichotomy`,
`HigherDimDynamics.AllDegreePhase`, and `HigherDimDynamics.AllDimSuite`.
-/

noncomputable section
namespace HigherDimDynamics.Community

/-- All-degree CM lattice endomorphism and invariant 2-torsion point `S`
bridged directly into `BoundaryDichotomy.imaginaryRoot` and
`BoundaryDichotomy.swapTranslate` on `ℂ ⧸ Λ`. -/
theorem cm_lattice_and_boundary_invariance (d : ℕ) (hd : 2 ≤ d) :
    letI := Classical.propDecidable
    let c : ℕ := if Even d then 1 else 0
    let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
    let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
    let Λα : AddSubgroup Λ := (Λ.map (LinearMap.mulLeft ℂ α).toAddMonoidHom).comap Λ.subtype
    let S : ℂ := (1 - (c : ℂ) + α) / 2
    let Sbar : ℂ ⧸ Λ := QuotientAddGroup.mk S
    α ^ 2 - (c : ℂ) * α + (d : ℂ) = 0 ∧
    0 < α.im ∧
    (c : ℤ) ^ 2 - 4 * (d : ℤ) < 0 ∧
    (∀ z ∈ Λ, α * z ∈ Λ) ∧
    Λα.index = d ∧
    (2 : ℂ) * S ∈ Λ ∧
    S ∉ Λ ∧
    α * S - S ∈ Λ ∧
    (∀ t : ℂ ⧸ Λ,
      t + Sbar ≠ t ∧
      t + Sbar + Sbar = t ∧
      -(t + Sbar) - (t + Sbar) - Sbar = -t - t - Sbar) := by
  let := Classical.propDecidable
  intro c α Λ Λα S Sbar
  have hcm := Conjectures.Erdos.Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget.1 d hd
  change α ^ 2 - (c : ℂ) * α + (d : ℂ) = 0 ∧ 0 < α.im ∧ (∀ z ∈ Λ, α * z ∈ Λ) ∧
    Λα.index = d ∧ (2 : ℂ) * S ∈ Λ ∧ S ∉ Λ ∧ α * S - S ∈ Λ at hcm
  obtain ⟨heq, him, hstab, hidx, h2S, hSnot, hfix⟩ := hcm
  have hc01 : (c : ℤ) = 0 ∨ (c : ℤ) = 1 := by
    by_cases h : Even d <;> simp [c, h]
  have himag : (c : ℤ) ^ 2 - 4 * (d : ℤ) < 0 :=
    HigherDimDynamics.BoundaryDichotomy.imaginaryRoot (by exact_mod_cast hd) hc01
  have htors : Sbar + Sbar = 0 := by
    change QuotientAddGroup.mk (S + S) = (0 : ℂ ⧸ Λ)
    rw [QuotientAddGroup.eq_zero_iff]
    simpa [two_mul] using h2S
  have hnz : Sbar ≠ 0 := by
    intro h0
    exact hSnot ((QuotientAddGroup.eq_zero_iff S).mp h0)
  have hswap : ∀ t : ℂ ⧸ Λ,
      t + Sbar ≠ t ∧ t + Sbar + Sbar = t ∧
        -(t + Sbar) - (t + Sbar) - Sbar = -t - t - Sbar :=
    fun t => HigherDimDynamics.BoundaryDichotomy.swapTranslate t Sbar htors hnz
  exact ⟨heq, him, himag, hstab, hidx, h2S, hSnot, hfix, hswap⟩

/-- Symmetric-cube triple invariance, exact degree `2 * (m^2 + m + 1)`, and
unbounded-degree corollary bridged to `BoundaryDichotomy.{ellipticDegree,
unboundedDegree, swapDegree}`. -/
theorem symmetric_cube_and_unbounded_degree (d : ℕ) (hd : 2 ≤ d) :
    letI := Classical.propDecidable
    let c : ℕ := if Even d then 1 else 0
    let α : ℂ := ((c : ℝ) + Complex.I * Real.sqrt (4 * (d : ℝ) - (c : ℝ) ^ 2)) / 2
    let Λ : AddSubgroup ℂ := AddSubgroup.closure ({(1 : ℂ), α} : Set ℂ)
    let S : ℂ := (1 - (c : ℂ) + α) / 2
    (∀ B : ℕ, ∃ m : ℕ, 2 ≤ m ∧ B < 1 ^ 2 + m ^ 2 + (m + 1) ^ 2 ∧
      1 ^ 2 + m ^ 2 + (m + 1) ^ 2 = 2 * (m ^ 2 + m + 1)) ∧
    (∀ m : ℕ, 2 ≤ m →
      (∀ t₁ t₂ : ℂ, t₁ - t₂ ∈ Λ →
        (m : ℂ) * t₁ - (m : ℂ) * t₂ ∈ Λ ∧
        (-((m + 1 : ℕ) : ℂ) * t₁) - (-((m + 1 : ℕ) : ℂ) * t₂) ∈ Λ) ∧
      (∀ t : ℂ,
        t + (m : ℂ) * t + (-((m + 1 : ℕ) : ℂ) * t) = 0 ∧
        α * ((m : ℂ) * t) = (m : ℂ) * (α * t) ∧
        α * (-((m + 1 : ℕ) : ℂ) * t) = -((m + 1 : ℕ) : ℂ) * (α * t))) ∧
    ((1 : ℤ) ^ 2 + 1 ^ 2 + (-2 : ℤ) ^ 2 = 6 ∧
      (∀ e : ℕ, 2 * e = 1 + 1 + 2 ^ 2 → e = 3) ∧
      ∀ t : ℂ,
        t + (t + S) + (-(2 : ℂ) * t - S) = 0 ∧
        (t + S) - (t + S) ∈ Λ ∧
        t - ((t + S) + S) ∈ Λ ∧
        (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (t + S) - S) ∈ Λ ∧
        α * (t + S) - (α * t + S) ∈ Λ ∧
        α * (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (α * t) - S) ∈ Λ) := by
  let := Classical.propDecidable
  intro c α Λ S
  have h2 := Conjectures.Erdos.Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget.2.1 d hd
  change (∀ m : ℕ, 2 ≤ m →
      1 ^ 2 + m ^ 2 + (m + 1) ^ 2 = 2 * (m ^ 2 + m + 1) ∧
      (∀ t₁ t₂ : ℂ, t₁ - t₂ ∈ Λ →
        (m : ℂ) * t₁ - (m : ℂ) * t₂ ∈ Λ ∧
        (-((m + 1 : ℕ) : ℂ) * t₁) - (-((m + 1 : ℕ) : ℂ) * t₂) ∈ Λ) ∧
      (∀ t : ℂ,
        t + (m : ℂ) * t + (-((m + 1 : ℕ) : ℂ) * t) = 0 ∧
        α * ((m : ℂ) * t) = (m : ℂ) * (α * t) ∧
        α * (-((m + 1 : ℕ) : ℂ) * t) = -((m + 1 : ℕ) : ℂ) * (α * t))) ∧
    ((1 : ℤ) ^ 2 + 1 ^ 2 + (-2 : ℤ) ^ 2 = 6 ∧
      ∀ t : ℂ,
        t + (t + S) + (-(2 : ℂ) * t - S) = 0 ∧
        (t + S) - (t + S) ∈ Λ ∧
        t - ((t + S) + S) ∈ Λ ∧
        (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (t + S) - S) ∈ Λ ∧
        α * (t + S) - (α * t + S) ∈ Λ ∧
        α * (-(2 : ℂ) * t - S) - (-(2 : ℂ) * (α * t) - S) ∈ Λ) at h2
  obtain ⟨hDm, hbdry⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro B
    obtain ⟨m, hm, hgt⟩ := HigherDimDynamics.BoundaryDichotomy.unboundedDegree B
    exact ⟨m, hm, by simpa using hgt,
      by simpa using HigherDimDynamics.BoundaryDichotomy.ellipticDegree m⟩
  · intro m hm
    exact (hDm m hm).2
  · exact ⟨hbdry.1, fun _ h => HigherDimDynamics.BoundaryDichotomy.swapDegree h, hbdry.2⟩

/-- Equal-multidegree Baker/Macaulay binomial budget and hyperplane filtration
column bound for all `N ≥ 1, d ≥ 2, k ≥ 1, c ≥ 1`. -/
theorem equal_multidegree_macaulay_budget (N d k : ℕ) (hN : 1 ≤ N) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    let e : ℕ := (N + 1) * (d ^ k - 1)
    (Finset.range k).sum (fun i => (N + 1) * (d - 1) * d ^ i) = e ∧
    d ^ (N * k) < Nat.choose (e + N) N ∧
    Nat.choose (e + N) N ≤ ((N + 1) * d ^ k) ^ N ∧
    ∀ c : ℕ, 1 ≤ c →
      let t : ℕ := (e + N) / (2 * N * c)
      2 * c * t * Nat.choose (e + N - 1) (N - 1) ≤ Nat.choose (e + N) N := by
  exact Conjectures.Erdos.Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget.2.2.1 N d k hN hd hk

/-- All-degree Puiseux Jacobian-budget exponent `Sp` and phase-ratio bound `U`. -/
def puiseuxSp (d p : ℕ) : ℕ :=
  letI := Classical.propDecidable
  let a : ℕ := padicValNat p d
  let K : ℕ := p ^ (a + 1)
  let T : ℕ := 2 * (d - 1)
  let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
  if d < K then a
  else
    let B : ℕ := Nat.log p T
    let g : ℕ := T / (K - 1)
    let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
    let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
    let E : ℕ := ks.sup (fun k =>
      let wk : ℕ := padicValNat p k - a
      Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
    B + g + E

def puiseuxU (d : ℕ) : ℕ :=
  d.primeFactors.prod (fun p => p ^ puiseuxSp d p)

/-- Unified Puiseux phase-ratio bridge combining exact prime-power collapse
`U(p^a) = p^a`, explicit bounds at `d = 6, 10, 12`, revisit-to-`E` spacing,
and `AllDimSuite.noSevenTurn` / `AllDegreePhase.sixthBound`. -/
theorem puiseux_phase_ratio_and_alldimsuite_bridge :
    (∀ p a : ℕ, Nat.Prime p → 1 ≤ a → puiseuxU (p ^ a) = p ^ a) ∧
    puiseuxU 6 = 3 * 2 ^ 17 ∧
    puiseuxU 10 = 5 * 2 ^ 77 ∧
    puiseuxU 12 = 2 ^ 22 * 3 ^ 25 ∧
    (puiseuxU 7 = 7 ∧ ∀ e i : ℕ, 0 < e → i * (2 * e) ≠ 7 * e) ∧
    (∀ z B O : ℕ, z + O = 3 + B → ¬ 6 ≤ B - O → 3 * 2 ^ z ≤ 768 ∧ 768 ≤ puiseuxU 6) ∧
    (letI := Classical.propDecidable
     ∀ (d p : ℕ), 2 ≤ d → Nat.Prime p → p ∣ d →
       let a : ℕ := padicValNat p d
       let K : ℕ := p ^ (a + 1)
       let T : ℕ := 2 * (d - 1)
       let ks : Finset ℕ := (Finset.range d).filter (fun k => 1 ≤ k ∧ K ∣ k)
       K ≤ d →
       let Q : ℝ := (T : ℝ) / ((K - 1 : ℕ) : ℝ) - 1 / (d : ℝ)
       let M : ℕ := T * ks.sup (fun k => max k (d - k) * ((d - 1) / (k - 1)))
       let E : ℕ := ks.sup (fun k =>
         let wk : ℕ := padicValNat p k - a
         Nat.floor ((wk : ℝ) * Real.log (Q * (M : ℝ)) / Real.log ((d : ℝ) / (k : ℝ))))
       ∀ (m : ℕ) (seq : Fin m → ℕ),
         (∀ i : Fin m, seq i ∈ ks) →
         1 ≤ (M : ℝ) * Q * Finset.univ.prod (fun i : Fin m => (seq i : ℝ) / (d : ℝ)) →
         Finset.univ.sum (fun i : Fin m => padicValNat p (seq i) - a) ≤ E) := by
  have h7 : Nat.Prime 7 := by decide
  let := Classical.propDecidable
  have h4 := Conjectures.Erdos.Ms19HigherdimCmSymmetricCubicAndMacaulayPuiseuxBudget.2.2.2
  have hpp' : ∀ p a : ℕ, Nat.Prime p → 1 ≤ a → puiseuxU (p ^ a) = p ^ a := by
    intro p a hp ha
    have h := h4.1 p a hp ha
    unfold puiseuxU puiseuxSp
    exact h
  have h6' : puiseuxU 6 = 3 * 2 ^ 17 := by
    unfold puiseuxU puiseuxSp
    exact h4.2.1
  have h10' : puiseuxU 10 = 5 * 2 ^ 77 := by
    unfold puiseuxU puiseuxSp
    exact h4.2.2.1
  have h12' : puiseuxU 12 = 2 ^ 22 * 3 ^ 25 := by
    unfold puiseuxU puiseuxSp
    exact h4.2.2.2.1
  refine ⟨hpp', h6', h10', h12', ?_, ?_, ?_⟩
  · exact ⟨by simpa using hpp' 7 1 h7 (Nat.le_refl 1),
      HigherDimDynamics.AllDimSuite.noSevenTurn⟩
  · intro z B O hacc hblk
    refine ⟨HigherDimDynamics.AllDegreePhase.sixthBound hacc hblk, ?_⟩
    rw [h6']
    norm_num
  · exact h4.2.2.2.2

end HigherDimDynamics.Community
