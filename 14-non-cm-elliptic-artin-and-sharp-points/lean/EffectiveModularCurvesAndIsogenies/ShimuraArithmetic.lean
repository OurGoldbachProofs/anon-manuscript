module
public import EffectiveModularCurvesAndIsogenies.LevelWindow
public import EffectiveModularCurvesAndIsogenies.CongruenceIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
theorem correction_le (n : ℕ) (hn : 0 < n) : correction n ≤ 12 + psi n := by
  by_cases h : n ≤ 195
  · exact (through_195 n hn h).1
  · have := beyond_window n (by omega)
    omega

theorem genus_identity (n : ℕ) (hn : 0 < n) :
    12 * genus n + 3 * nuTwo n + 4 * nuThree n + 6 * cusp n = 12 + psi n := by
  have h := branch_integrality n hn
  have b := correction_le n hn
  unfold genus correction at *
  omega

theorem shimura_formula (n : ℕ) (hn : 0 < n) :
    (genus n : ℚ) = 1 + (CongruenceSubgroup.Gamma0 n).index / (12 : ℚ)
      - (nuTwo n : ℚ)/4 - (nuThree n : ℚ)/3 - (cusp n : ℚ)/2 := by
  rw [congruence_index n hn]
  have h : 12 * (genus n : ℚ) + 3 * nuTwo n + 4 * nuThree n + 6 * cusp n = 12 + psi n := by
    exact_mod_cast genus_identity n hn
  linarith only [h]

/-- Euler characteristic of the bipartite map with the indicated orbit counts. -/
theorem euler_characteristic (n : ℕ) (hn : 0 < n) :
    2 * genus n + (psi n + nuTwo n)/2 + (psi n + 2*nuThree n)/3 + cusp n =
      2 + psi n := by
  have := genus_identity n hn
  omega

theorem genus_tail (n : ℕ) (hn : 195 < n) : 3 ≤ genus n := by
  have h := beyond_window n hn
  have := genus_identity n (by omega)
  unfold correction at h
  omega

theorem genus_classification (n : ℕ) (hn : 0 < n) :
    (genus n = 0 ↔ n ∈ genusZero) ∧ (genus n = 1 ↔ n ∈ genusOne) ∧
      (genus n = 2 ↔ n ∈ genusTwo) := by
  by_cases h : n ≤ 195
  · exact (through_195 n hn h).2
  · have := genus_tail n (by omega)
    simp only [genusZero, genusOne, genusTwo, List.mem_cons, List.mem_nil_iff]
    grind (splits := 50)

theorem census_sizes :
    genusZero.Nodup ∧ genusOne.Nodup ∧ genusTwo.Nodup ∧
    genusZero.length = 15 ∧ genusOne.length = 12 ∧ genusTwo.length = 8 := by
  decide +kernel

theorem not_multiplicative :
    Nat.Coprime 2 7 ∧ genus (2*7) ≠ genus 2 * genus 7 := by
  have h₂ := (genus_classification 2 (by decide)).1.mpr (by decide)
  have h := (genus_classification 14 (by decide)).2.1.mpr (by decide)
  rw [show 2*7=14 by decide, h₂, h, zero_mul]
  decide

def naiveGenus (n : ℕ) : ℚ :=
  1 + (psi n : ℚ)/12 - (nuTwo n : ℚ)/4 - (nuThree n : ℚ)/3 - n.divisors.card / (2 : ℚ)

theorem cusp_wall_nine :
    cusp 9 = 4 ∧ (Nat.divisors 9).card = 3 ∧ genus 9 = 0 ∧ naiveGenus 9 = 1/2 := by
  obtain ⟨s,t,u,v⟩ := level_9
  have d : (Nat.divisors 9).card = 3 := by decide +kernel
  norm_num [naiveGenus, genus, correction, s,t,u,v,d]

theorem cusp_wall_sixteen :
    cusp 16 = 6 ∧ (Nat.divisors 16).card = 5 ∧ genus 16 = 0 ∧ naiveGenus 16 = 1/2 := by
  obtain ⟨s,t,u,v⟩ := level_16
  have d : (Nat.divisors 16).card = 5 := by decide +kernel
  norm_num [naiveGenus, genus, correction, s,t,u,v,d]

theorem cusp_wall_thirty_six :
    cusp 36 = 12 ∧ (Nat.divisors 36).card = 9 ∧ genus 36 = 1 ∧ naiveGenus 36 = 5/2 := by
  obtain ⟨s,t,u,v⟩ := level_36
  have d : (Nat.divisors 36).card = 9 := by decide +kernel
  norm_num [naiveGenus, genus, correction, s,t,u,v,d]

#print axioms correction_le
#print axioms genus_identity
#print axioms shimura_formula
#print axioms euler_characteristic
#print axioms genus_tail
#print axioms genus_classification
#print axioms census_sizes
#print axioms not_multiplicative
#print axioms cusp_wall_nine
#print axioms cusp_wall_sixteen
#print axioms cusp_wall_thirty_six
end EffectiveModularCurvesAndIsogenies
