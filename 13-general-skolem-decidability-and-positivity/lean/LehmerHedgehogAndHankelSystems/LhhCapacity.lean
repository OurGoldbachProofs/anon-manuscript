module
public import LehmerHedgehogAndHankelSystems.LhhParity
public import LehmerHedgehogAndHankelSystems.LhhInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma radicand_one {P : ℤ[X]} (h : P.coeff 0 = 1) : (radicand P).coeff 0 = 1 := by
  simp [radicand, graeffe_constant, h]

lemma radicand_degree (P : ℤ[X]) : (radicand P).natDegree ≤ 2*P.natDegree := by
  have e := graeffe_degree P
  have e' := graeffe_degree (graeffe P)
  exact natDegree_mul_le.trans (by omega)

lemma radicand_bound {P : ℤ[X]} {R : ℝ} (hr : 1 ≤ R)
    (h : ∀ z : ℂ, aeval z P = 0 → ‖z⁻¹‖ ≤ R) (z : ℂ) (hz : aeval z (radicand P) = 0) :
    ‖z⁻¹‖ ≤ R^4 := by
  have he : ∀ w : ℂ, aeval w (graeffe P) = 0 → ‖w⁻¹‖ ≤ R^2 := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := graeffe_preimage hw
    rw [← inv_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) _
  rw [radicand, _root_.map_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact (he _ hz).trans (pow_le_pow_right₀ hr (by decide : 2 ≤ 4))
  obtain ⟨w,hw,rfl⟩ := graeffe_preimage hz
  rw [← inv_pow, norm_pow, show 4 = 2*2 from rfl, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (he w hw) _

lemma cap_floor {cap : Set ℂ → ℝ} (hp : PolyaRadical cap) {P : ℤ[X]}
    (h0 : P.coeff 0 = 1) (hi : Irreducible P) (ht : P.comp (-X) ≠ P)
    (hw : HasWanderingRoot P) (hc : 0 ≤ cap (slits (radicand P))) :
    1 ≤ cap (slits (radicand P)) := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨f,hf,_⟩ := dimitrov_series h0
  obtain ⟨r,hr⟩ := hp _ _ (radicand_one h0) hf.2 b (hc.trans_lt hb) hb
  obtain ⟨N,hN,he⟩ := dimitrov_hankel h0 hi ht hw hf (r+1)
  have low : (1 : ℝ) ≤ |((moments N f).det : ℝ)| := by
    change (1 : ℝ) ≤ |((hankel N f).det : ℝ)|
    exact_mod_cast he
  have hn : 0 < N := by omega
  exact (pow_lt_one₀ (hc.trans hb.le) hb' (show N^2 ≠ 0 by positivity)).not_ge
    (low.trans (hr N (by omega)))

lemma unpaired_bound {cap : Set ℂ → ℝ} (hd : Dubinin cap) (hp : PolyaRadical cap)
    {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P) (ht : P.comp (-X) ≠ P)
    (hw : HasWanderingRoot P) :
    ∃ z : ℂ, aeval z P = 0 ∧ 2 ≤ ‖z⁻¹‖ ^ (4 * P.natDegree) := by
  classical
  let S := (P.aroots ℂ).toFinset
  have mem : ∀ z : ℂ, z ∈ S ↔ aeval z P = 0 := by
    intro z
    unfold S
    rw [Multiset.mem_toFinset, mem_aroots, and_iff_right hi.ne_zero]
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image (fun z => ‖z⁻¹‖)
    (by obtain ⟨w,hw',_⟩ := hw; exact ⟨w,(mem w).mpr hw'⟩)
  let R := max 1 ‖z⁻¹‖
  have hr : 1 ≤ R := le_max_left _ _
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hroot : ∀ x : ℂ, aeval x P = 0 → ‖x⁻¹‖ ≤ R := by
    intro x hx
    exact (hmax x ((mem x).mpr hx)).trans (le_max_right _ _)
  have hn := normalized_degree h0 hi
  obtain ⟨hc,hcap⟩ := hd _ _ _ (radicand_one h0) (by positivity : 0 < 2 * P.natDegree)
    (radicand_degree P) (by positivity : 0 < R^4) (radicand_bound hr hroot)
  have hf := cap_floor hp h0 hi ht hw hc
  have hh : 4 ≤ (R^(4*P.natDegree))^2 := by
    rw [← pow_mul, show 4 * P.natDegree * 2 = 4 * (2 * P.natDegree) by omega, pow_mul R 4]
    exact le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hf)) hcap
  have e : 2 ≤ R^(4*P.natDegree) := by
    nlinarith only [hh, pow_nonneg hr'.le (4*P.natDegree)]
  refine ⟨z,(mem z).mp hz,?_⟩
  unfold R at e
  rcases le_total 1 ‖z⁻¹‖ with h | h
  · rwa [max_eq_right h] at e
  · rw [max_eq_left h, one_pow] at e
    norm_num at e

lemma wandering_contract {P : ℤ[X]} (hw : HasWanderingRoot P)
    (h : expand ℤ 2 (contract 2 P) = P) : HasWanderingRoot (contract 2 P) := by
  obtain ⟨z,hz,h0,ht⟩ := hw
  refine ⟨z^2, by rw [← expand_aeval, h, hz], pow_ne_zero _ h0, ?_⟩
  intro n hn
  rw [← pow_mul]
  exact ht _ (by positivity)

theorem reciprocal_house {cap : Set ℂ → ℝ} (hd : Dubinin cap) (hp : PolyaRadical cap)
    {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P) (hw : HasWanderingRoot P) :
    ∃ z : ℂ, aeval z P = 0 ∧ 2 ≤ ‖z⁻¹‖ ^ (4 * P.natDegree) := by
  by_cases ht : P.comp (-X) = P
  · have eq := even_contract ht
    have he := natDegree_expand 2 (contract 2 P)
    rw [eq] at he
    have hn := normalized_degree h0 hi
    have hlt : (contract 2 P).natDegree < P.natDegree := by omega
    have hi' : Irreducible (contract 2 P) :=
      of_irreducible_expand (by decide : 2 ≠ 0) (by rw [eq]; exact hi)
    obtain ⟨z,hz,hm⟩ := reciprocal_house hd hp
      (by rw [coeff_contract (by decide : 2 ≠ 0), zero_mul, h0]) hi' (wandering_contract hw eq)
    obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    rw [← inv_pow, norm_pow, ← pow_mul] at hm
    refine ⟨w, by rw [← eq, expand_aeval, hz], ?_⟩
    rwa [show 4*P.natDegree = 2*(4*(contract 2 P).natDegree) by omega]
  exact unpaired_bound hd hp h0 hi ht hw
termination_by P.natDegree

#print axioms radicand_one
#print axioms radicand_degree
#print axioms radicand_bound
#print axioms cap_floor
#print axioms unpaired_bound
#print axioms wandering_contract
#print axioms reciprocal_house

end LehmerHedgehogAndHankelSystems

