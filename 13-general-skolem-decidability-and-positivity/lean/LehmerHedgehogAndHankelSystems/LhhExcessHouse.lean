module
public import LehmerHedgehogAndHankelSystems.LhhHouse
public import LehmerHedgehogAndHankelSystems.LhhKummer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

theorem excess_capacity {p : ℕ} (hp : p.Prime) {P : ℤ[X]} (h0 : P.coeff 0 = 1)
    (hi : Irreducible P) (he : (p : ℤ[X])^2 ∣ P^p - expand ℤ p P)
    {cap : Set ℂ → ℝ} (ha : PolyaPower p cap) (hc : 0 ≤ cap (slits P)) :
    1 ≤ cap (slits P) := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨f,_,hf,hm⟩ := excess_minors hp h0 hi he
  obtain ⟨r,hr⟩ := ha _ _ h0 hf b (hc.trans_lt hb) hb
  obtain ⟨N,hN,hD⟩ := hm (r+1)
  have low : (1 : ℝ) ≤ |((moments N f).det : ℝ)| := by
    change (1 : ℝ) ≤ |((hankel N f).det : ℝ)|
    exact_mod_cast hD
  have hn : 0 < N := by omega
  exact (pow_lt_one₀ (hc.trans hb.le) hb' (show N^2 ≠ 0 by positivity)).not_ge
    (low.trans (hr N (by omega)))

/-- With extra congruence precision only d arms are required. -/
theorem excess_house {p : ℕ} (hp : p.Prime) {cap : Set ℂ → ℝ}
    (hd : Dubinin cap) (ha : PolyaPower p cap)
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) (hn : P.coeff 0 ≠ 0)
    (he : (p : ℤ[X])^2 ∣ P.reverse^p - expand ℤ p P.reverse) :
    ∃ z : ℂ, aeval z P = 0 ∧ 4 ≤ ‖z‖ ^ P.natDegree := by
  classical
  obtain ⟨hir,heq⟩ := reverse_data hn hi
  have h0 : P.reverse.coeff 0 = 1 := (coeff_zero_reverse P).trans hm.leadingCoeff
  have hn' := normalized_degree h0 hir
  have hdeg : 0 < (P.map (algebraMap ℤ ℂ)).natDegree := by
    rw [hm.natDegree_map, ← heq]
    exact hn'
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  rw [IsRoot, eval_map_algebraMap] at hw
  let S := (P.aroots ℂ).toFinset
  have mem (x : ℂ) : x ∈ S ↔ aeval x P = 0 := by
    simp only [S, Multiset.mem_toFinset, mem_aroots, and_iff_right hi.ne_zero]
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image (fun z => ‖z‖) ⟨w,(mem w).mpr hw⟩
  have hz0 : z ≠ 0 := by
    intro h
    have ht := (mem z).mp hz
    rw [h, aeval_def, eval₂_at_zero] at ht
    exact hn (by simpa using ht)
  have hb (x : ℂ) (hx : aeval x P.reverse = 0) : ‖x⁻¹‖ ≤ ‖z‖ := by
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, aeval_def, eval₂_at_zero, h0, map_one] at hx
      exact one_ne_zero hx
    apply hmax x⁻¹
    rw [mem, ← reverse_zero_iff P (inv_ne_zero hx0), inv_inv]
    exact hx
  obtain ⟨hc,hcap⟩ := hd P.reverse P.reverse.natDegree ‖z‖ h0 hn' le_rfl
    (norm_pos_iff.mpr hz0) hb
  have hl := excess_capacity hp h0 hir he ha hc
  rw [heq] at hcap
  exact ⟨z,(mem z).mp hz,(le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 4)
    (one_le_pow₀ hl)).trans hcap⟩

theorem excess_house_two {cap : Set ℂ → ℝ} (hd : Dubinin cap) (ha : PolyaRadical cap)
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) (hn : P.coeff 0 ≠ 0)
    (he : (2 : ℤ[X])^2 ∣ P.reverse^2 - expand ℤ 2 P.reverse) :
    ∃ z : ℂ, aeval z P = 0 ∧ 4 ≤ ‖z‖ ^ P.natDegree := by
  exact excess_house Nat.prime_two hd ha hm hi hn (by simpa using he)

#print axioms excess_capacity
#print axioms excess_house
#print axioms excess_house_two

end LehmerHedgehogAndHankelSystems

