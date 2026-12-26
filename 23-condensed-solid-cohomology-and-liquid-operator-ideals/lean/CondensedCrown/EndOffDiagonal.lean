import CondensedCrown.EndPairs
import CondensedCrown.EndDiagonal

/-! Commuting with all diagonal masks forces the off-diagonal part to decay. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


theorem agree (hp : 2 ≤ p) (f g : matrices p) :
    operate p f = operate p g ↔
      ∀ n, ∃ N, ∀ i ≥ N, ∀ j, digit p n (cell (raw f) i j) = digit p n (cell (raw g) i j) := by
  rw [← sub_eq_zero,← RingHom.map_sub (operate p) f g,ideal_criterion hp]
  change decays (raw f - raw g) ↔ _
  simp only [decays,cell_sub,RingHom.map_sub,sub_eq_zero]

lemma central_agree (hp : 2 ≤ p) {f : matrices p}
    (hf : operate p f ∈ Subring.center (End (corona p))) (g : matrices p) (n : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ j,
      digit p n (cell (raw (g * f)) i j) = digit p n (cell (raw (f * g)) i j) := by
  apply (agree hp _ _).mp _ n
  rw [map_mul,map_mul]
  exact (Subring.mem_center_iff.mp hf) _

lemma cut (hp : 2 ≤ p) {f : matrices p}
    (hf : operate p f ∈ Subring.center (End (corona p))) (S : Set ℕ) (n : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ j, i ∈ S → j ∉ S → digit p n (cell (raw f) i j) = 0 := by
  classical
  let x (i : ℕ) : Scalar p := if i ∈ S then 1 else 0
  obtain ⟨N,hN⟩ := central_agree hp hf (diag hp x) n
  refine ⟨N,fun i hi j hsi hsj => ?_⟩
  have e := hN i hi j
  rw [left_diag,right_diag,show x i = 1 from ite_eq_left hsi,
    show x j = 0 from ite_eq_right hsj,one_mul,mul_zero,map_zero] at e
  exact e

theorem off_diagonal (hp : 2 ≤ p) {f : matrices p}
    (hf : operate p f ∈ Subring.center (End (corona p))) (n : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ j, i ≠ j → digit p n (cell (raw f) i j) = 0 := by
  by_contra! h
  let R := fun i j => digit p n (cell (raw f) i j) ≠ 0
  have hr : ∀ N, ∃ i j, N ≤ i ∧ N ≤ j ∧ i ≠ j ∧ R i j := by
    intro N
    obtain ⟨M,hM⟩ := column_bound (col_finite hp f) N n
    obtain ⟨i,hi,j,hij,hz⟩ := h (max M N)
    exact ⟨i,j,by omega,le_of_not_gt (fun hj => hz (hM i (by omega) j hj)),hij,hz⟩
  obtain ⟨S,hS⟩ := separate R hr
  obtain ⟨N,hN⟩ := cut hp hf S n
  obtain ⟨i,j,hi,hsi,hsj,hz⟩ := hS N
  exact hz (hN i hi j hsi hsj)

end CondensedCrown.Corona
