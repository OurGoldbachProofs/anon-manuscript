import CondensedAnalytic.LiquidTheory.StackRows

/-! A rectangular matrix theorem with infinitely many dyadic output
blocks. The lower bound may use entirely different coordinate corners. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open Approx Spectrum
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] {T : LSeq p →L[ℝ] LSeq q}
  {a r σ K : ℝ}

structure Rows (c : ℕ) where
  input (j : ℕ) : Fin (2^(j+c)) ↪ ℕ
  output (j : ℕ) : Fin (2^j) ↪ ℕ
  matrix (j : ℕ) : Matrix (Fin (2^j)) (Fin (2^(j+c))) ℝ
  covers : ∀ i, ∃ j k, output j k = i
  unique : ∀ j j' k k', output j k = output j' k' → j = j'

variable {c : ℕ} (D : Rows c)

def Rows.Bound (σ K : ℝ) :=
  ∀ j i, ∑ l, |D.matrix j i l| ≤ K * ((2:ℝ)^j) ^ (-σ)

def Rows.Realizes (T : LSeq p →L[ℝ] LSeq q) :=
  ∀ x : LSeq p, ∀ j i, T x (D.output j i) = ∑ l, D.matrix j i l * x (D.input j l)

theorem Rows.only_one {U : LSeq p →L[ℝ] LSeq q} (h : D.Realizes T) (k : D.Realizes U) :
    T = U := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  obtain ⟨j,l,rfl⟩ := D.covers i
  exact (h x j l).trans (k x j l).symm

theorem Rows.of_sum {W : ∀ j, Signs (2^(j+c))} (hw : ∀ j, (W j).IsHadamard)
    (hs : HasSum (fun j => panel p q (D.input j) (D.output j) (D.matrix j) (W j)) T) :
    D.Realizes T := by
  intro x j i
  let L := ContinuousLinearMap.apply ℝ (LSeq q) x
  let P := coord q (D.output j i)
  have h := ((hs.map L L.continuous).map P P.continuous)
  let g := fun k => panel p q (D.input k) (D.output k) (D.matrix k) (W k) x (D.output j i)
  have hg : ∀ k, k ≠ j → g k = 0 := by
    intro k hk
    apply panel_out
    rintro ⟨l,he⟩
    exact hk (D.unique _ _ _ _ he)
  exact (h.unique (hasSum_single j hg)).trans (panel_in _ _ _ _ (hw j) _ _)

lemma put_sparse (q : ℝ≥0∞) [Fact (1 ≤ q)] (e : Fin n ↪ ℕ) (x : Fin n → ℝ) :
    (Function.support (put q e x : ℕ → ℝ)).Finite :=
  (Set.finite_range e).subset fun i hi => by
    by_contra he
    exact hi (put_out e x he)

theorem Rows.construct (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hk : 0 ≤ K)
    (h : D.Bound σ K) (hr : 0 < r) (hu : r < 1) (he : powerRate p q σ r < 0) :
    ∃ T : LSeq p →L[ℝ] LSeq q, D.Realizes T ∧ ∃ (φ : ℕ → LSeq p →L[ℝ] ℝ) (y : ℕ → LSeq q),
      HasSum (atoms φ y) T ∧ Moment (size φ y) r ∧
      (∀ i, (Function.support (y i : ℕ → ℝ)).Finite) ∧
      ∑' i, size φ y i ^ r ≤ ∑' j, budget p q K σ r c j := by
  choose W hw using fun j => sylvester (j+c)
  let φ := fun j => padded (probe p (D.input j) (W j))
  let y := fun j => padded (emit q (D.output j) (D.matrix j) (W j))
  let U := fun j => panel p q (D.input j) (D.output j) (D.matrix j) (W j)
  have hh (j : ℕ) : Moment (size (φ j) (y j)) r ∧
      ∑' i, size (φ j) (y j) i ^ r ≤ budget p q K σ r c j := by
    obtain ⟨h₁,h₂⟩ := panel_cost p q (D.input j) (D.output j) (hw j)
      (by positivity) (h j) hr
    exact ⟨h₁.summable,h₁.tsum_eq.le.trans (h₂.trans (budget_bound p q hk hr σ c j))⟩
  have ht (j : ℕ) : HasSum (atoms (φ j) (y j)) (U j) := pad_sum _ _
  obtain ⟨T,hT,hs,hx⟩ := stack hr hu (budget_sum he K c) hh ht
  refine ⟨T,D.of_sum hw hT,_,_,hs,hx.1,?_,hx.2⟩
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := Nat.pairEquiv.surjective i
  rw [flatten_pair]
  change (Function.support (y j l : ℕ → ℝ)).Finite
  by_cases hl : l < 2^(j+c)
  · unfold y padded
    rw [dite_eq_left hl]
    exact put_sparse _ _ _
  · unfold y
    rw [padded_zero _ (le_of_not_gt hl)]
    exact (Set.finite_empty).subset fun _ hi => False.elim (hi rfl)

theorem Rows.liquid (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hk : 0 ≤ K)
    (h : D.Bound σ K) (ha : 0 < a) (hu : a ≤ 1) (he : gap p q a < σ) :
    ∃ T : LSeq p →L[ℝ] LSeq q, D.Realizes T ∧ LiquidExpansion T a := by
  obtain ⟨r,hr,hr',he'⟩ := choose_rate p q ha he
  obtain ⟨T,hT,φ,y,hs,hx,_⟩ := D.construct p q hk h hr (hr'.trans_le hu) he'
  exact ⟨T,hT,φ,y,hs,r,hr,hr',hx⟩

theorem Rows.criterion (hp : p ≤ 2) (hq : 2 ≤ q) (hk : 0 ≤ K) (h : D.Bound σ K)
    (hT : D.Realizes T) {k : ℝ} (hk' : 0 < k) (hc : Corners T hq σ k)
    (ha : 0 < a) (hu : a ≤ 1) :
    LiquidExpansion T a ↔ gap p q a < σ := by
  refine ⟨strict_lower hp hq hk' hc hu,fun he => ?_⟩
  obtain ⟨U,hU,hx⟩ := D.liquid p q hk h ha hu he
  exact (D.only_one hU hT) ▸ hx

end CondensedAnalytic.LiquidTheory.Mixed
