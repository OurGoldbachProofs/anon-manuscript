import CondensedCrown.EndRealize
import CondensedCrown.EndValuation
import CondensedCrown.EndOffDiagonal

/-! Divisibility in the quotient is eventual divisibility of every entry. -/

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


abbrev Algebra (p : ℕ) := End (corona p)

def vanishesAt (f : matrices p) (k : ℕ) : Prop :=
  ∃ N, ∀ i ≥ N, ∀ j, digit p k (cell (raw f) i j) = 0

def multipleAt (k : ℕ) (x : Algebra p) : Prop :=
  ∃ y : Algebra p, x = (p : Algebra p)^k * y

lemma scaled_cell (hp : 2 ≤ p) (k : ℕ) (f : matrices p) (i j : ℕ) :
    cell (raw ((p : matrices p)^k * f)) i j = (p : Scalar p)^k * cell (raw f) i j := by
  have e : (p : matrices p)^k = constant hp ((p : Scalar p)^k) := by
    rw [map_pow,map_natCast]
  rw [e]
  exact left_diag hp (fun _ => (p : Scalar p)^k) f i j

lemma scale_operator (p k : ℕ) (f : matrices p) :
    operate p ((p : matrices p)^k * f) = (p : Algebra p)^k * operate p f := by
  rw [map_mul,map_pow,map_natCast]

variable [Fact p.Prime]

lemma divide_matrix (k : ℕ) (f : matrices p) (h : vanishesAt f k) :
    ∃ g : matrices p, operate p f = (p : Algebra p)^k * operate p g := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨N,hN⟩ := h
  let a := fun i j => if N ≤ i then cell (raw f) i j else 0
  have ha (i j : ℕ) : digit p k (a i j) = 0 := by
    unfold a
    split
    · exact hN _ (by assumption) _
    rw [map_zero]
  choose y hy using fun i j => digit_factor k (ha i j)
  have he (i j n : ℕ) (h : digit p (k+n) (cell (raw f) i j) = 0) :
      digit p n (y i j) = 0 := by
    rw [← digit_scale k,← hy]
    unfold a
    split
    · exact h
    rw [map_zero]
  have hr (i : ℕ) : rowDecay (y i) := by
    intro n
    obtain ⟨M,hM⟩ := row_finite (raw f) i (k+n)
    exact ⟨M,fun j hj => he i j n (hM j hj)⟩
  have hc (j : ℕ) : rowDecay (fun i => y i j) := by
    intro n
    obtain ⟨M,hM⟩ := col_finite hp f j (k+n)
    exact ⟨M,fun i hi => he i j n (hM i hi)⟩
  obtain ⟨g,hg⟩ := realize hp y hr hc
  refine ⟨g,?_⟩
  rw [← scale_operator,agree hp]
  intro n
  refine ⟨N,fun i hi j => ?_⟩
  rw [scaled_cell hp,hg,← hy,show a i j = _ from ite_eq_left hi]

theorem multiple_iff (k : ℕ) (f : matrices p) :
    multipleAt k (operate p f) ↔ vanishesAt f k := by
  have hp := (Fact.out : p.Prime).two_le
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨g,rfl⟩ := operate_surjective hp y
    rw [← scale_operator,agree hp] at hy
    obtain ⟨N,hN⟩ := hy k
    refine ⟨N,fun i hi j => ?_⟩
    rw [hN i hi j,scaled_cell hp]
    exact (digit_scale k 0 _).mpr (digit_zero _)
  intro h
  obtain ⟨g,hg⟩ := divide_matrix k f h
  exact ⟨operate p g,hg⟩

theorem separated (x : Algebra p) (h : ∀ n, multipleAt n x) : x = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨f,rfl⟩ := operate_surjective hp x
  rw [ideal_criterion hp]
  exact fun n => (multiple_iff n f).mp (h n)

theorem cancel_scalar (n : ℕ) {x : Algebra p} (h : (p : Algebra p)^n * x = 0) : x = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨f,rfl⟩ := operate_surjective hp x
  rw [← scale_operator,ideal_criterion hp] at h
  rw [ideal_criterion hp]
  intro k
  obtain ⟨N,hN⟩ := h (n+k)
  refine ⟨N,fun i hi j => (digit_scale n k _).mp ?_⟩
  rw [← scaled_cell hp]
  exact hN i hi j

end CondensedCrown.Corona
