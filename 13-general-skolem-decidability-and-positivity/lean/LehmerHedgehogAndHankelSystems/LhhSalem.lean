module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Filter Polynomial

/-- The set of moduli, with its maximum expressed by IsGreatest. -/
def rootModuli (s : Multiset ℂ) : Set ℝ := {a | ∃ z ∈ s, ‖z‖ = a}

/-- A profile is numerical. No restriction on a field of definition is imposed. -/
def SalemProfile (n : ℕ) (τ : ℝ) (s : Multiset ℂ) : Prop :=
  1 < τ ∧ ∃ u : Multiset ℂ, s = (τ : ℂ) ::ₘ (τ : ℂ)⁻¹ ::ₘ u ∧
    u.card + 2 = 2*n ∧ ∀ z ∈ u, ‖z‖ = 1

lemma salem_moduli {n : ℕ} {τ : ℝ} {s : Multiset ℂ} (h : SalemProfile n τ s) :
    s.card = 2*n ∧ IsGreatest (rootModuli s) τ ∧
      (s.map (fun z => max 1 ‖z‖)).prod = τ := by
  obtain ⟨ht,u,rfl,hn,hu⟩ := h
  have ht₀ := zero_lt_one.trans ht
  have he : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
  have hi : ‖(τ : ℂ)⁻¹‖ ≤ 1 := by rw [norm_inv, he]; exact inv_le_one_of_one_le₀ ht.le
  refine ⟨by simpa [Multiset.card_cons] using hn, ⟨⟨τ,by simp,he⟩,?_⟩,?_⟩
  · rintro a ⟨z,hz,rfl⟩
    simp only [Multiset.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact he.le
    · exact hi.trans ht.le
    · exact (hu _ hz).le.trans ht.le
  · have hprod : (u.map (fun z => max 1 ‖z‖)).prod = 1 := by
      apply Multiset.prod_eq_one
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      rw [hu z hz, max_self]
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      hprod, max_eq_left hi, he, max_eq_right ht.le, one_mul, mul_one]

/-- For a monic polynomial with this actual multiset of roots, the measure
is exactly the house. No assumption of a uniform gap is made. -/
theorem salem_house_measure {P : Polynomial ℂ} (hm : P.Monic) {n : ℕ} {τ : ℝ}
    (h : SalemProfile n τ P.roots) :
    P.natDegree = 2*n ∧ IsGreatest (rootModuli P.roots) τ ∧ P.mahlerMeasure = τ := by
  obtain ⟨hd,hh,hM⟩ := salem_moduli h
  refine ⟨(IsAlgClosed.splits P).natDegree_eq_card_roots.trans hd,hh,?_⟩
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hm.leadingCoeff, norm_one, one_mul, hM]

noncomputable def salemThreshold (n : ℕ) : ℝ := (2 : ℝ) ^ ((↑(4*(2*n) : ℕ) : ℝ)⁻¹)

theorem salem_threshold_bounds {n : ℕ} (hn : 0 < n) :
    1 < salemThreshold n ∧ salemThreshold n ^ (4*(2*n)) = 2 ∧
    (4*(2*n) : ℝ) * (salemThreshold n - 1) ≤ 1 := by
  have h₁ : 1 < salemThreshold n := Real.one_lt_rpow (by norm_num) (by positivity)
  have h₂ : salemThreshold n ^ (4*(2*n)) = 2 :=
    Real.rpow_inv_natCast_pow (by norm_num) (by positivity)
  refine ⟨h₁,h₂,?_⟩
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ salemThreshold n - 1) (4*(2*n))
  rw [show 1 + (salemThreshold n - 1) = salemThreshold n by ring, h₂] at hb
  push_cast at hb
  linarith

theorem salem_threshold_limit : Tendsto salemThreshold atTop (nhds 1) := by
  have h : Tendsto (fun n : ℕ => (↑(4*(2*n) : ℕ) : ℝ)) atTop atTop := by
    push_cast
    exact Tendsto.const_mul_atTop (by norm_num)
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have he := (Real.continuousAt_const_rpow (a := 2) (b := 0)).tendsto.comp h.inv_tendsto_atTop
  unfold salemThreshold
  simpa only [Function.comp_def, Pi.inv_apply, Real.rpow_zero] using he

/-- Counterexample to a deduction using only the radial profile and house bound.
The unit entries below are numerical placeholders and need not be conjugates. -/
theorem salem_profile_wall {c : ℝ} (hc : 1 < c) (N : ℕ) :
    ∃ n ≥ N, ∃ s, SalemProfile n (salemThreshold n) s ∧
      IsGreatest (rootModuli s) (salemThreshold n) ∧ salemThreshold n ^ (4*(2*n)) = 2 ∧
      (s.map (fun z => max 1 ‖z‖)).prod < c := by
  obtain ⟨n,hn,hN,hnc⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    ((eventually_ge_atTop N).and (salem_threshold_limit.eventually_lt_const hc))).exists
  obtain ⟨h₁,h₂,_⟩ := salem_threshold_bounds (by omega : 0 < n)
  let u := Multiset.replicate (2*n-2) (1 : ℂ)
  let s := (salemThreshold n : ℂ) ::ₘ (salemThreshold n : ℂ)⁻¹ ::ₘ u
  have hs : SalemProfile n (salemThreshold n) s := by
    refine ⟨h₁,u,rfl,?_,?_⟩
    · unfold u
      rw [Multiset.card_replicate]
      omega
    · intro z hz
      rw [(Multiset.mem_replicate.mp hz).2, norm_one]
  have hm := salem_moduli hs
  exact ⟨n,hN,s,hs,hm.2.1,h₂,hm.2.2.trans_lt hnc⟩

/-- Transfer of the reciprocal-root version of the house bound to an
actual integral polynomial, retaining the degree in the exponent. -/
theorem salem_sz_transfer {P : Polynomial ℤ} (hm : P.Monic) {n : ℕ} {τ : ℝ}
    (h : SalemProfile n τ (P.aroots ℂ))
    (hs : ∃ z : ℂ, aeval z P = 0 ∧ 2 ≤ ‖z⁻¹‖ ^ (4 * P.natDegree)) :
    P.mapMahlerMeasure (algebraMap ℤ ℂ) = τ ∧ salemThreshold n ≤ τ := by
  obtain ⟨hd,_,he⟩ := salem_house_measure (hm.map (algebraMap ℤ ℂ)) h
  rw [hm.natDegree_map] at hd
  obtain ⟨z,hz,hl⟩ := hs
  rw [hd] at hl
  have hz' : z ∈ P.aroots ℂ := mem_aroots.mpr ⟨hm.ne_zero,hz⟩
  obtain ⟨ht,u,hu,hc,hu'⟩ := h
  have hn : 0 < n := by omega
  have ht₀ := zero_lt_one.trans ht
  have hv : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
  have hi : ‖z⁻¹‖ ≤ τ := by
    rw [hu, Multiset.mem_cons, Multiset.mem_cons] at hz'
    rcases hz' with rfl | rfl | hz'
    · rw [norm_inv, hv]
      exact (inv_le_one_of_one_le₀ ht.le).trans ht.le
    · rw [inv_inv, hv]
    · rw [norm_inv, hu' z hz', inv_one]
      exact ht.le
  obtain ⟨hgt,hpow,_⟩ := salem_threshold_bounds hn
  refine ⟨he, (pow_le_pow_iff_left₀ (zero_le_one.trans hgt.le) ht₀.le
    (by positivity : 4*(2*n) ≠ 0)).mp ?_⟩
  rw [hpow]
  exact hl.trans (pow_le_pow_left₀ (norm_nonneg _) hi _)

#print axioms salem_moduli
#print axioms salem_house_measure
#print axioms salem_threshold_bounds
#print axioms salem_threshold_limit
#print axioms salem_profile_wall
#print axioms salem_sz_transfer

end LehmerHedgehogAndHankelSystems
