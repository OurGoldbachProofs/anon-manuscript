import Mathlib
import EffectiveSUnitAndSubspace.FactorPartitions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.PowerCurveCuts

/-! Cutting a power orbit by a polynomial. A minimal relation gives a ratio of
two distinct monomials. A height gap turns the ratio bound into an index bound. -/

variable {F I : Type*} [Field F]

theorem block_pair {s : Finset I} {z : I → F}
    (h : FactorPartitions.MinimalZero s z) (h0 : ∀ i, z i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j := by
  classical
  obtain ⟨j,hj⟩ := h.1
  have hc : 1 < s.card := by
    by_contra! hle
    have h1 := Finset.card_pos.mpr h.1
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    simpa [h0] using h.2.1
  obtain ⟨i,hi,hij⟩ := Finset.exists_mem_ne hc j
  exact ⟨i,hi,j,hj,hij⟩

theorem term_ratio (a b : I → F) (i j : I) (n : ℕ) :
    (a i * b i ^ n) / (a j * b j ^ n) = (a i / a j) * (b i / b j)^n := by
  rw [div_pow, mul_div_mul_comm]

theorem ratio_unique {u c : F} (hu : u ≠ 0) (hc : c ≠ 0)
    (independent : ∀ k : ℕ, 0 < k → u^k ≠ 1) :
    Function.Injective fun n : ℕ => c * u^n := by
  suffices sep : ∀ i j : ℕ, i < j → c * u^i ≠ c * u^j by
    intro i j h
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (sep i j lt h).elim
    · exact eq
    · exact (sep j i gt h.symm).elim
  intro i j hlt he
  have heq := mul_left_cancel₀ hc he
  apply independent (j-i) (Nat.sub_pos_of_lt hlt)
  apply mul_left_cancel₀ (pow_ne_zero i hu)
  rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq]

def BlockHeight (z : I → F) (height : F → ℝ) (B : ℝ) : Prop :=
  ∀ s, FactorPartitions.MinimalZero s z →
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → height (z i / z j) ≤ B

def PowerHeight (height : F → ℝ) : Prop :=
  ∀ c u : F, c ≠ 0 → u ≠ 0 → ∀ n : ℕ,
    (n : ℝ) * height u ≤ height (c * u^n) + height c

theorem index_bound [Fintype I] [Nonempty I] (a b : I → F) (n : ℕ) (height : F → ℝ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (power : PowerHeight height) {gap bound coeff : ℝ}
    (pos : 0 < gap) (lower : ∀ i j, i ≠ j → gap ≤ height (b i / b j))
    (upper : ∀ i j, i ≠ j → height (a i / a j) ≤ coeff)
    (unit : BlockHeight (fun i => a i * b i^n) height bound)
    (cut : ∑ i, a i * b i^n = 0) : (n : ℝ) ≤ (bound + coeff) / gap := by
  let z := fun i => a i * b i^n
  have hz (i : I) : z i ≠ 0 := mul_ne_zero (ha i) (pow_ne_zero n (hb i))
  obtain ⟨s,_,hm⟩ := FactorPartitions.choose_block _ z Finset.univ_nonempty cut
  obtain ⟨i,hi,j,hj,ne⟩ := block_pair hm hz
  have h := unit s hm i hi j hj ne
  dsimp only at h
  rw [term_ratio] at h
  apply (le_div_iff₀ pos).2
  exact (mul_le_mul_of_nonneg_left (lower i j ne) (Nat.cast_nonneg n)).trans
    ((power _ _ (div_ne_zero (ha i) (ha j)) (div_ne_zero (hb i) (hb j)) n).trans
      (add_le_add h (upper i j ne)))

theorem min_order {a b p : ℕ} (hp : 1 < p) (ha : a ≠ 0) (hb : b ≠ 0)
    (i j : ℕ) (oa : p^i ∣ a) (ea : ¬p^(i+1) ∣ a) (ob : p^j ∣ b) (eb : ¬p^(j+1) ∣ b) :
    p^(min i j) ∣ Nat.gcd a b ∧ ¬p^(min i j+1) ∣ Nat.gcd a b ∧
      min i j ≤ Nat.log p (max a b) := by
  have hd : p^(min i j) ∣ a := dvd_trans (pow_dvd_pow p (min_le_left i j)) oa
  have he : p^(min i j) ∣ b := dvd_trans (pow_dvd_pow p (min_le_right i j)) ob
  refine ⟨Nat.dvd_gcd hd he, ?_, ?_⟩
  · intro h
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle] at h
      exact ea (h.trans (Nat.gcd_dvd_left a b))
    · rw [min_eq_right hle] at h
      exact eb (h.trans (Nat.gcd_dvd_right a b))
  · have hm : max a b ≠ 0 := (lt_of_lt_of_le (Nat.pos_of_ne_zero hb) (le_max_right a b)).ne'
    exact (Nat.le_log_iff_pow_le hp hm).2 ((Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd).trans
      (le_max_left a b))

theorem finite_prefix (g : ℕ → ℝ) (slope C : ℝ) (N : ℕ)
    (tail : ∀ n, N < n → g n ≤ C + slope * n)
    (hs : 0 ≤ slope) :
    ∃ B : ℝ, ∀ n : ℕ, g n ≤ B + slope * n := by
  obtain ⟨m,hm⟩ := ((Set.finite_Iic N).image g).exists_le
  refine ⟨max C m, fun n => ?_⟩
  rcases le_or_gt n N with hn | hn
  · have h : g n ≤ m := hm _ ⟨n,hn,rfl⟩
    exact (h.trans (le_max_right C m)).trans
      (le_add_of_nonneg_right (mul_nonneg hs (Nat.cast_nonneg n)))
  · exact (tail n hn).trans (add_le_add_left (le_max_left C m) _)

end EffectiveSUnitAndSubspace.PowerCurveCuts

#print axioms EffectiveSUnitAndSubspace.PowerCurveCuts.block_pair
#print axioms EffectiveSUnitAndSubspace.PowerCurveCuts.term_ratio
#print axioms EffectiveSUnitAndSubspace.PowerCurveCuts.ratio_unique
#print axioms EffectiveSUnitAndSubspace.PowerCurveCuts.index_bound
#print axioms EffectiveSUnitAndSubspace.PowerCurveCuts.min_order
#print axioms EffectiveSUnitAndSubspace.PowerCurveCuts.finite_prefix
