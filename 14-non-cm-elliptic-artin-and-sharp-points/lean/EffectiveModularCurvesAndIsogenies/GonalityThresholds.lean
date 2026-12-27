module
public import EffectiveModularCurvesAndIsogenies.ShimuraArithmetic
public import EffectiveModularCurvesAndIsogenies.ModularIsogenyInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open CongruenceSubgroup

theorem spectral_transfer {I g : ℕ → ℕ} {gap : ℕ → ℝ}
    (s : SpectralComparison I g gap) {n : ℕ} (hn : 0 < n) :
    325 * I n ≤ 32768 * g n := by
  have h := mul_le_mul_of_nonneg_right (s.kimSarnak n hn) (Nat.cast_nonneg (α := ℝ) (I n))
  have h' : 325 * (I n : ℝ) ≤ 32768 * (g n : ℝ) := by
    linarith only [s.liYau n hn, h]
  exact_mod_cast h'

theorem strict_boundary (i : ℕ) :
    2 * 32768 < 325*i ↔ 202 ≤ i := by omega

theorem nearby_indices :
    psi 199 = 200 ∧ psi 200 = 360 ∧ psi 201 = 272 ∧ psi 202 = 306 := by
  have r := row_power 199 1 (by norm_num) (by decide)
  have s := row_product level_8 level_25 (by decide) (by decide) (by decide)
  have t := row_product level_3 level_67 (by decide) (by decide) (by decide)
  have u := row_product level_2 level_101 (by decide) (by decide) (by decide)
  exact ⟨r.1, s.1, t.1, u.1⟩

theorem gonality_by_index {g : ℕ → ℕ} {gap : ℕ → ℝ}
    (s : SpectralComparison psi g gap) {n : ℕ} (hn : 0 < n) (h : 202 ≤ psi n) :
    2 < g n := by
  have := spectral_transfer s hn
  omega

theorem gonality_large {g : ℕ → ℕ} {gap : ℕ → ℝ}
    (s : SpectralComparison psi g gap) {n : ℕ} (hn : 202 ≤ n) : 2 < g n :=
  gonality_by_index s (by omega) (hn.trans (index_ge _ (by omega)))

theorem gonality_neighbors {g : ℕ → ℕ} {gap : ℕ → ℝ}
    (s : SpectralComparison psi g gap) : 2 < g 200 ∧ 2 < g 201 := by
  obtain ⟨_,h,k,_⟩ := nearby_indices
  exact ⟨gonality_by_index s (by decide) (by omega), gonality_by_index s (by decide) (by omega)⟩

def oggLevels : List ℕ :=
  [22,23,26,28,29,30,31,33,35,37,39,40,41,46,47,48,50,59,71]

theorem ogg_data : oggLevels.length = 19 ∧ oggLevels.Nodup ∧
    (∀ n ∈ oggLevels, n ≤ 71 ∧ n ∉ genusZero ∧ n ∉ genusOne) := by
  decide +kernel

theorem ogg_transfer {g : ℕ → ℕ} {gap : ℕ → ℝ} (s : SpectralComparison psi g gap)
    (small : ∀ n, 0 < n → n ≤ 201 → (2 ≤ genus n ∧ g n = 2 ↔ n ∈ oggLevels))
    {n : ℕ} (hn : 0 < n) : 2 ≤ genus n ∧ g n = 2 ↔ n ∈ oggLevels := by
  by_cases h : n ≤ 201
  · exact small n hn h
  have hg := gonality_large s (show 202 ≤ n by omega)
  exact ⟨fun k => by omega, fun k => by have := (ogg_data.2.2 n k).1; omega⟩

def infinitePointCeiling (d : ℕ) := 65536*d/325

theorem bounded_degree_finite {P : Type*} {I g gQ : ℕ → ℕ} {gap : ℕ → ℝ}
    {X : ℕ → ℕ → Set P} (s : SpectralComparison I g gap) (f : FreyFaltings gQ X)
    {n d : ℕ} (hn : 0 < n) (hg : g n ≤ gQ n) (hi : n ≤ I n)
    (h : infinitePointCeiling d < n) : (X n d).Finite := by
  apply f.finite n d hn
  have := spectral_transfer s hn
  unfold infinitePointCeiling at h
  omega

theorem infinite_levels {P : Type*} {I g gQ : ℕ → ℕ} {gap : ℕ → ℝ}
    {X : ℕ → ℕ → Set P} (s : SpectralComparison I g gap) (f : FreyFaltings gQ X)
    {n d : ℕ} (hn : 0 < n) (hg : g n ≤ gQ n) (hi : n ≤ I n)
    (h : (X n d).Infinite) : n ≤ infinitePointCeiling d :=
  le_of_not_gt (fun b => h (bounded_degree_finite s f hn hg hi b))

def signedGammaOne (n : ℕ) := Gamma1 n ⊔ Subgroup.closure {-1}

theorem signed_inclusion (n : ℕ) : signedGammaOne n ≤ Gamma0 n := by
  refine sup_le (Gamma1_in_Gamma0 n) ((Subgroup.closure_le _).mpr ?_)
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  change -1 ∈ Gamma0 n
  simp [Gamma0_mem]

theorem both_levels {P : Type*} {g gQ : ℕ → ℕ} {gap : ℕ → ℝ} {X : ℕ → ℕ → Set P}
    (H : ℕ → Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (s : SpectralComparison (fun n => (H n).index) g gap) (f : FreyFaltings gQ X)
    {n d : ℕ} (hn : 0 < n) (hg : g n ≤ gQ n)
    (level : H n = Gamma0 n ∨ H n = signedGammaOne n) (h : (X n d).Infinite) :
    n ≤ infinitePointCeiling d := by
  have : NeZero n := ⟨hn.ne'⟩
  apply infinite_levels s f hn hg _ h
  have hi := index_ge n hn
  rw [← congruence_index n hn] at hi
  rcases level with h0 | h1
  · rwa [h0]
  · rw [h1]
    have : (signedGammaOne n).FiniteIndex :=
      Subgroup.finiteIndex_of_le (show Gamma1 n ≤ signedGammaOne n from le_sup_left)
    exact hi.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero)
      (Subgroup.index_dvd_of_le (signed_inclusion n)))

#print axioms spectral_transfer
#print axioms strict_boundary
#print axioms nearby_indices
#print axioms gonality_by_index
#print axioms gonality_large
#print axioms gonality_neighbors
#print axioms ogg_data
#print axioms ogg_transfer
#print axioms bounded_degree_finite
#print axioms infinite_levels
#print axioms signed_inclusion
#print axioms both_levels
end EffectiveModularCurvesAndIsogenies
