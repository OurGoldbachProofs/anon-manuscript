import TwistCompatibility.Elliptic.Analytic.MixedWindow
import TwistCompatibility.Elliptic.Mixed.GaussianClass

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

open Mixed Module

variable {S : Finset ℕ} {X C A : ℝ} {N : ℕ}
    {U P : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    {B : Submodule F U} {B₀ : Submodule F B}

def scoreClass (hs : OddSupport S) (a : Label S) (z : Targets)
    (spaces : ℕ → Submodule F U) (q : ℕ) : Prop :=
  matchesClass hs a q ∧ z.s₁ = z.r₁ ∧ Mixed.s (spaces q) = z.r₂

/-- Localization and parity are required only at primes of the selected class. -/
theorem score_iff (hs : OddSupport S) (a : Label S) (z : Targets)
    (φ : ℕ → Dual F B) (spaces : ℕ → Submodule F U)
    (L : ∀ q ∈ window X, matchesClass hs a q → Localization B (spaces q) P z.split)
    (hl : z.split = true → ∀ q hq hm, reads (L q hq hm) (φ q))
    (hr : z.r₂ ≤ 1) (hw : ∀ q ∈ window X, matchesClass hs a q → Mixed.s (spaces q) % 2 = z.w)
    (q : ℕ) (hq : q ∈ window X) :
    scoreClass hs a z spaces q ↔ jointClass hs a z φ q := by
  apply and_congr_right
  intro hm
  apply and_congr_right
  intro _
  exact test_equivalence (L q hq hm) (φ q)
    (fun ht => reads_zero (hl ht q hq hm)) hr (hw q hq hm)

theorem score_estimate (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F B)
    (spaces : ℕ → Submodule F U)
    (L : ∀ q ∈ window X, matchesClass hs a q → Localization B (spaces q) P z.split)
    (hl : z.split = true → ∀ q hq hm, reads (L q hq hm) (φ q))
    (ht : z.r₂ ≤ 1) (hw : ∀ q ∈ window X, matchesClass hs a q → Mixed.s (spaces q) % 2 = z.w)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (ha : 0 ≤ A) (hk : extraMoments hs a z ρ φ X (A * scale N X)) :
    |logWeight X (scoreClass hs a z spaces) - X / (4 * 2 ^ S.card) * (rate z ρ : ℝ)| ≤
      (16 * C + A) * scale N X := by
  rw [weight_congr (score_iff hs a z φ spaces L hl ht hw)]
  exact mixed_estimate H hs a z ρ φ hN hx hr ha hk

theorem score_empty (hs : OddSupport S) (a : Label S) (z : Targets)
    (ρ : Dual F B₀) (φ : ℕ → Dual F B) (spaces : ℕ → Submodule F U)
    (L : ∀ q ∈ window X, matchesClass hs a q → Localization B (spaces q) P z.split)
    (hl : z.split = true → ∀ q hq hm, reads (L q hq hm) (φ q))
    (ht : z.r₂ ≤ 1) (hw : ∀ q ∈ window X, matchesClass hs a q → Mixed.s (spaces q) % 2 = z.w)
    (hr : consistent hs a z ρ φ X) (hz : rate z ρ = 0) :
    (window X).filter (scoreClass hs a z spaces) = ∅ := by
  rw [filter_congr (score_iff hs a z φ spaces L hl ht hw)]
  exact joint_empty hs a z ρ φ hr hz

theorem varying_iff {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {R : Submodule F V} (z : Targets) (ρ : Dual F R) :
    varying z ρ ↔ 0 < rate z ρ ∧ rate z ρ < 1 := by
  constructor
  · rintro ⟨h₁, hw, hs, hd, hr, hh⟩
    have he : rate z ρ = 1 - (2 ^ h R : ℚ)⁻¹ := by
      simp [rate, proportion, h₁, hw, hs, hd, hr]
    rw [he]
    exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hh.ne')),
      sub_lt_self _ (by positivity)⟩
  rintro ⟨hp, hl⟩
  rcases rate_cases z ρ with ⟨h₀, _⟩ | ⟨h₁, _⟩ | ⟨hv, _⟩
  · exact False.elim (hp.ne' h₀)
  · exact False.elim (hl.ne h₁)
  exact hv

theorem score_constant (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F B)
    (spaces : ℕ → Submodule F U)
    (L : ∀ q ∈ window X, matchesClass hs a q → Localization B (spaces q) P z.split)
    (hl : z.split = true → ∀ q hq hm, reads (L q hq hm) (φ q))
    (ht : z.r₂ ≤ 1) (hw : ∀ q ∈ window X, matchesClass hs a q → Mixed.s (spaces q) % 2 = z.w)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (hc : rate z ρ = 0 ∨ rate z ρ = 1) :
    |logWeight X (scoreClass hs a z spaces) - X / (4 * 2 ^ S.card) * (rate z ρ : ℝ)| ≤
      16 * C * scale N X := by
  rw [weight_congr (score_iff hs a z φ spaces L hl ht hw)]
  apply mixed_constant H hs a z ρ φ hN hx hr
  rw [varying_iff]
  rintro ⟨hp, hl⟩
  exact hc.elim hp.ne' hl.ne

/-- A single analytic hypothesis suffices whenever each nonzero section
sign extends on split primes to a character of order greater than two. -/
theorem score_character (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F B)
    (spaces : ℕ → Submodule F U)
    (L : ∀ q ∈ window X, matchesClass hs a q → Localization B (spaces q) P z.split)
    (hl : z.split = true → ∀ q hq hm, reads (L q hq hm) (φ q))
    (ht : z.r₂ ≤ 1) (hw : ∀ q ∈ window X, matchesClass hs a q → Mixed.s (spaces q) % 2 = z.w)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (hk : characterSections hs a z ρ φ) :
    |logWeight X (scoreClass hs a z spaces) - X / (4 * 2 ^ S.card) * (rate z ρ : ℝ)| ≤
      32 * C * scale N X ∧
    (budget (32 * C) S.card N X ≤ X →
      (0 < rate z ρ ↔ ∃ q ∈ window X, scoreClass hs a z spaces q)) := by
  have ha := mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) H.1
  have hm := character_moments H hs a z ρ φ hN hx hk
  rw [show 32 * C = 16 * C + 16 * C by ring]
  refine ⟨score_estimate H hs a z ρ φ spaces L hl ht hw hN hx hr ha hm, ?_⟩
  intro hlarge
  rw [mixed_reachable H hs a z ρ φ hN hx hr ha hm hlarge]
  exact exists_congr (fun q => and_congr_right fun hq =>
    (score_iff hs a z φ spaces L hl ht hw q hq).symm)

theorem score_count (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : Label S) (z : Targets) (ρ : Dual F B₀) (φ : ℕ → Dual F B)
    (spaces : ℕ → Submodule F U)
    (L : ∀ q ∈ window X, matchesClass hs a q → Localization B (spaces q) P z.split)
    (hl : z.split = true → ∀ q hq hm, reads (L q hq hm) (φ q))
    (ht : z.r₂ ≤ 1) (hw : ∀ q ∈ window X, matchesClass hs a q → Mixed.s (spaces q) % 2 = z.w)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hr : consistent hs a z ρ φ X)
    (ha : 0 ≤ A) (hk : extraMoments hs a z ρ φ X (A * scale N X))
    (hlarge : budget (16 * C + A) S.card N X ≤ X) (hp : 0 < rate z ρ) :
    X / (16 * 2 ^ S.card * Real.log (2 * X)) ≤ ((window X).filter (scoreClass hs a z spaces)).card := by
  rw [filter_congr (score_iff hs a z φ spaces L hl ht hw)]
  exact count_lower hx (mixed_lower H hs a z ρ φ hN hx hr ha hk hlarge hp)

/-- A positive class is equivalent to success in the window. The indexing type
can record the real sign as well as the residue label. The old subspace, its
rational part and the local images may vary with that index. -/
theorem some_label {ι : Type} (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (a : ι → Label S) (z : ι → Targets) (B : ι → Submodule F U)
    (B₀ : ∀ i, Submodule F (B i)) (ρ : ∀ i, Dual F (B₀ i)) (φ : ∀ i, ℕ → Dual F (B i))
    (P : ι → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module F (P i)]
    [∀ i, FiniteDimensional F (P i)] (spaces : ι → ℕ → Submodule F U)
    (L : ∀ i q, q ∈ window X → matchesClass hs (a i) q →
      Localization (B i) (spaces i q) (P i) (z i).split)
    (hl : ∀ i, (z i).split = true → ∀ q hq hm, reads (L i q hq hm) (φ i q))
    (ht : ∀ i, (z i).r₂ ≤ 1)
    (hw : ∀ i q, q ∈ window X → matchesClass hs (a i) q → Mixed.s (spaces i q) % 2 = (z i).w)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X)
    (hr : ∀ i, consistent hs (a i) (z i) (ρ i) (φ i) X)
    (ha : 0 ≤ A) (hk : ∀ i, extraMoments hs (a i) (z i) (ρ i) (φ i) X (A * scale N X))
    (hlarge : budget (16 * C + A) S.card N X ≤ X) :
    (∃ i, 0 < rate (z i) (ρ i)) ↔
    ∃ q ∈ window X, ∃ i, scoreClass hs (a i) (z i) (spaces i) q := by
  have he (i : ι) := mixed_reachable H hs (a i) (z i) (ρ i) (φ i) hN hx (hr i) ha (hk i) hlarge
  have hf (i : ι) := score_iff hs (a i) (z i) (φ i) (spaces i) (L i) (hl i) (ht i) (hw i)
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨q, hq, hj⟩ := (he i).mp hi
    exact ⟨q, hq, i, (hf i q hq).mpr hj⟩
  rintro ⟨q, hq, i, hj⟩
  exact ⟨i, (he i).mpr ⟨q, hq, (hf i q hq).mp hj⟩⟩

namespace GaussianTest
open Mixed.Gaussian

def target : Targets := ⟨0, 0, 0, 0, true⟩

theorem mixed_half : varying target (0 : Dual F Gaussian.B₀) ∧
    rate target (0 : Dual F Gaussian.B₀) = 1/2 := by
  simp [varying, rate, target, Gaussian.dimensions, proportion]
  norm_num

theorem opposite_signs :
    (34 : ZMod 89)^2 = -1 ∧ (15 : ZMod 113)^2 = -1 ∧
    succeeds target (character 89 34) ∧ ¬succeeds target (character 113 15) := by
  have h : ¬quadratic 89 (1+34) := by unfold quadratic; decide +kernel
  have h' : quadratic 113 (1+15) := ⟨4, by decide +kernel⟩
  exact ⟨by decide +kernel, by decide +kernel, ⟨rfl, (success 89 34).mpr h⟩,
    fun hs => (success 113 15).mp hs.2 h'⟩

/-- In a single window two primes give the very same old residue class but
opposite outcomes, even when the indicator is tested only on split primes. -/
theorem no_old_indicator (f : ZMod 24 → ℂ) :
    ¬∀ q ∈ window 64, q % 24 = 17 → ∀ j : ZMod q, j^2 = -1 →
      f q = if succeeds target (character q j) then 1 else 0 := by
  intro he
  obtain ⟨h, h', ha, hb⟩ := opposite_signs
  have hq : 89 ∈ window 64 := (mem_window (by norm_num)).mpr (by norm_num)
  have hr : 113 ∈ window 64 := (mem_window (by norm_num)).mpr (by norm_num)
  have hu := he 89 hq rfl 34 h
  have hv := he 113 hr rfl 15 h'
  rw [ite_eq_left ha] at hu
  rw [ite_eq_right hb, show ((113 : ℕ) : ZMod 24) = ((89 : ℕ) : ZMod 24) by decide +kernel] at hv
  exact one_ne_zero (hu.symm.trans hv)

theorem no_character_expansion {ι : Type} [Fintype ι]
    (c : ι → ℂ) (χ : ι → DirichletCharacter ℂ 24) :
    ¬∀ q ∈ window 64, q % 24 = 17 → ∀ j : ZMod q, j^2 = -1 →
      (∑ i, c i * χ i q) = if succeeds target (character q j) then 1 else 0 :=
  no_old_indicator (fun x => ∑ i, c i * χ i x)

end GaussianTest

namespace ConstantSample

/-- This model tests the abstract localization hypotheses alone. It makes no
identification between its constant sample and residue signs of a curve. -/
abbrev Plane := Fin 2 → F
abbrev Ambient := F × Plane

def oldSpace : Submodule F Ambient := LinearMap.ker (LinearMap.snd F F Plane)

def localData : Localization oldSpace ⊤ Plane true where
  unit := 0
  twist := LinearMap.snd F F Plane
  pairing := Matrix.toBilin' 1
  perfect := Matrix.nondegenerate_toBilin'_iff.mpr
    (Matrix.nondegenerate_iff_det_ne_zero.mpr (by simp))
  localSize := by simp [Plane]
  reciprocity := by intros; simp
  sameKernel := by simp [oldSpace]
  torsion := ⟨(0, 1), Submodule.mem_top, one_ne_zero⟩

def allSpace (_ : ℕ) : Submodule F Ambient := ⊤

def zeroSigns (_ : ℕ) : Dual F oldSpace := 0

def oldSigns : Dual F (⊥ : Submodule F oldSpace) := 0

theorem fixed_sample (hs : OddSupport S) (a : Label S) (X : ℝ) :
    (∀ q, reads localData (zeroSigns q)) ∧
    consistent hs a GaussianTest.target oldSigns zeroSigns X ∧
    (∀ q, Mixed.s (allSpace q) % 2 = GaussianTest.target.w) ∧
    rate GaussianTest.target oldSigns = 1/2 ∧
    (window X).filter (scoreClass hs a GaussianTest.target allSpace) = ∅ := by
  have hd : finrank F oldSpace = 1 := by
    have he := (LinearMap.snd F F Plane).finrank_range_add_finrank_ker
    have hsnd : Function.Surjective (LinearMap.snd F F Plane) := fun x => ⟨(0,x), rfl⟩
    rw [LinearMap.range_eq_top.mpr hsnd, finrank_top, finrank_prod, finrank_self] at he
    exact Nat.add_left_cancel (he.trans (Nat.add_comm _ _))
  have hf (q : ℕ) : Mixed.s (allSpace q) = 2 := by
    rw [Mixed.s, allSpace, finrank_top]
    simp [Ambient, Plane, finrank_prod]
  refine ⟨fun _ _ => by simp [localData, zeroSigns], fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro q; rw [hf]; rfl
  · norm_num [rate, GaussianTest.target, oldSigns, proportion, Mixed.h, hd]
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  have ht := (mem_filter.mp hq).2.2.2
  rw [hf] at ht
  exact (by decide : 2 ≠ 0) ht

/-- On every sufficiently large window the claimed error estimate would fail
for this sample. A distribution theorem needs additional arithmetic information. -/
theorem estimate_fails (hs : OddSupport S) (a : Label S) (hx : 2 ≤ X)
    (ha : 0 ≤ A) (hlarge : budget A S.card N X ≤ X) :
    A * scale N X <
      |logWeight X (scoreClass hs a GaussianTest.target allSpace) -
        X / (4 * 2 ^ S.card) * (rate GaussianTest.target oldSigns : ℝ)| := by
  obtain ⟨_, _, _, hp, he⟩ := fixed_sample hs a X
  by_contra! h
  have hlo := mass_lower ha (show 1 / 2 ≤ (rate GaussianTest.target oldSigns : ℝ) by
    rw [hp]; norm_num) hlarge h
  rw [logWeight, ← sum_filter, he, sum_empty] at hlo
  have : 0 < X := by linarith
  exact (not_lt_of_ge hlo) (by positivity)

end ConstantSample

end TwistCompatibility.Elliptic.Analytic
