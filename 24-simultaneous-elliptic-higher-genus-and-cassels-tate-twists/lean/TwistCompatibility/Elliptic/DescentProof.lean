import TwistCompatibility.Elliptic.Sharp
import TwistCompatibility.Elliptic.Bounds
import TwistCompatibility.Genus2.Curves.Soundness
import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open Module
open TwistCompatibility.Genus2.Curves (matrix nullity_eq)
open TwistCompatibility.Genus2 (restrictedRank)
abbrev F := ZMod 2

def solutions (c : Curve) (l z : ℕ) :=
  LinearMap.ker (matrix (dim c) (rows c l z)).mulVecLin

theorem score_eq {c : Curve} (hc : valid c = true) {l z : ℕ}
    (hl : l ∈ labels) (hz : z ∈ choices c) :
    score c l z = finrank F (solutions c l z) := by
  apply nullity_eq
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  intro x hx
  rcases List.mem_append.mp hx with hb | ho
  · exact hc.1.2 l hl x hb
  · exact hc.2 z hz x ho

def possible (c : Curve) (l : ℕ) : Prop :=
  ∃ z ∈ choices c, finrank F (solutions c l z) ≤ 1

theorem hit_iff {c : Curve} (hc : c ∈ examples) {l : ℕ} (hl : l ∈ labels) :
    hits c l = true ↔ possible c l := by
  have hv := List.all_eq_true.mp localDimensions c hc
  simp only [hits, List.any_eq_true, decide_eq_true_eq, possible]
  exact exists_congr fun z => and_congr_right fun h => by rw [score_eq hv hl h]

theorem sharp_four :
    (¬ ∃ l ∈ labels, ∀ c ∈ examples, possible c l) ∧
    (∀ i < 4, ∃ l ∈ labels, ∀ c ∈ examples.eraseIdx i, possible c l) := by
  constructor
  · rintro ⟨l,hl,h⟩
    exact List.any_eq_false.mp four_fail l hl (List.all_eq_true.mpr fun c hc =>
      (hit_iff hc hl).mpr (h c hc))
  intro i hi
  obtain ⟨l,hl,h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp any_three i (List.mem_range.mpr hi))
  exact ⟨l,hl,fun c hc =>
    (hit_iff (List.mem_of_mem_eraseIdx hc) hl).mp (List.all_eq_true.mp h c hc)⟩

theorem zeroCount_congr {k x y : ℕ} (h : x % 2^k = y % 2^k) :
    zeroCount k x = zeroCount k y := by
  unfold zeroCount
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have he := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_mod_two_pow, List.mem_range.mp hi, decide_true, Bool.true_and] at he
  rw [he]

theorem oldBound {c : Curve} (hc : c ∈ [starA,starB,pairA,pairB]) {k : ℕ} {b : Bool}
    (h : boundCheck c k b = true) {l z : ℕ} (hl : l ∈ labels) (hz : z ∈ choices c) :
    (if b then 2*(k-zeroCount k z) else 2*zeroCount k z) ≤
      finrank F (solutions c l z) + (if b then 2 else 0) := by
  rw [← score_eq (List.all_eq_true.mp old_dimensions c hc) hl hz]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h z hz) l hl)

theorem shared_star {l x y : ℕ} (hl : l ∈ labels) (hx : x ∈ choices starA)
    (hy : y ∈ choices starB) (h : x % 2^3 = y % 2^3) :
    2 * zeroCount 3 x ≤ finrank F (solutions starA l x) ∧
    2 * (3-zeroCount 3 x) ≤ finrank F (solutions starB l y) + 2 ∧
    2 ≤ max (finrank F (solutions starA l x)) (finrank F (solutions starB l y)) := by
  have a := oldBound (by simp : starA ∈ [starA,starB,pairA,pairB]) starLeft hl hx
  have b := oldBound (by simp : starB ∈ [starA,starB,pairA,pairB]) starRight hl hy
  rw [← zeroCount_congr h] at b
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at a b
  exact ⟨a,b,by omega⟩

abbrev Extra (c : Curve) := (Fin (dim c) → F) →ₗ[F] (Fin 2 → F)

def retained (c : Curve) (l z : ℕ) (Q : Extra c) :=
  finrank F (solutions c l z ⊓ LinearMap.ker Q : Submodule F _)

theorem cost (c : Curve) (l z : ℕ) (Q : Extra c) :
    finrank F (solutions c l z) ≤ retained c l z Q + 2 := by
  have e := restrictedRank Q (solutions c l z)
  have t := (Submodule.finrank_le ((solutions c l z).map Q))
  rw [Module.finrank_pi, Fintype.card_fin] at t
  exact e.symm.le.trans ((Nat.add_le_add_right t _).trans (Nat.add_comm _ _).le)

/-- The extra two unit tests at the first new place may be arbitrary. -/
theorem two_prime_bound {l x y : ℕ} (hl : l ∈ labels) (hx : x ∈ choices pairA)
    (hy : y ∈ choices pairB) (h : x % 2^4 = y % 2^4) (Q : Extra pairA) (R : Extra pairB) :
    2 * zeroCount 4 x ≤ retained pairA l x Q + 2 ∧
    2 * (4-zeroCount 4 x) ≤ retained pairB l y R + 4 ∧
    2 ≤ max (retained pairA l x Q) (retained pairB l y R) := by
  have a := oldBound (by simp : pairA ∈ [starA,starB,pairA,pairB]) pairLeft hl hx
  have b := oldBound (by simp : pairB ∈ [starA,starB,pairA,pairB]) pairRight hl hy
  rw [← zeroCount_congr h] at b
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at a b
  have u := cost pairA l x Q
  have v := cost pairB l y R
  omega

theorem old_score_eq {c : Curve} (h : fullCheck c = true) :
    dim c - (TwistCompatibility.Genus2.Curves.rank (fullRows c) + 2) =
      finrank F (LinearMap.ker (matrix (dim c) (fullRows c)).mulVecLin) - 2 := by
  simp only [fullCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← nullity_eq _ _ h.1.2, Nat.sub_sub]

end TwistCompatibility.Elliptic.Descent
