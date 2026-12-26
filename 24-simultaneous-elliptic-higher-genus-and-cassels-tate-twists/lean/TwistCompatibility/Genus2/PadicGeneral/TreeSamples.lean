import TwistCompatibility.Genus2.PadicGeneral.Points
import TwistCompatibility.Genus2.Local.ClusterConstruction

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Sampling

open Elliptic.Odd Local.Topology
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}

/-- The ten pairwise distances determine the search interval. -/
def distances (r : Fin 5 → ℚ_[p]) : Finset ℤ :=
  (Finset.univ.filter fun ij : Fin 5 × Fin 5 => ij.1 ≠ ij.2).image
    fun ij => (r ij.1 - r ij.2).valuation

theorem in_distances (r : Fin 5 → ℚ_[p]) {i j : Fin 5} (h : i ≠ j) :
    (r i - r j).valuation ∈ distances r :=
  Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem populated (r : Fin 5 → ℚ_[p]) : (distances r).Nonempty :=
  ⟨_,in_distances r (show (0 : Fin 5) ≠ 1 by decide)⟩

def low (r : Fin 5 → ℚ_[p]) := (distances r).min' (populated r)
def high (r : Fin 5 → ℚ_[p]) := (distances r).max' (populated r)

def digit (p : ℕ) [Fact p.Prime] (n : ℤ) (u : ZMod p) : ℚ_[p] :=
  (p : ℚ_[p])^n * u.val

def tests (r : Fin 5 → ℚ_[p]) : Finset ℚ_[p] :=
  (Finset.univ.image r) ∪ Finset.univ.biUnion fun i =>
    (Finset.Icc (low r) (high r)).biUnion fun n =>
      (Finset.univ.erase (0 : ZMod p)).image fun u => r i + digit p n u

theorem test_count (r : Fin 5 → ℚ_[p]) :
    (tests r).card ≤ 5 + 5 * ((high r + 1 - low r).toNat * (p - 1)) := by
  let s := Finset.univ.erase (0 : ZMod p)
  have hs : s.card = p - 1 := by
    simp [s,Finset.card_erase_of_mem,ZMod.card]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa using (Finset.card_image_le (s := Finset.univ) (f := r))
  refine Finset.card_biUnion_le.trans ?_
  have h (i : Fin 5) :
      ((Finset.Icc (low r) (high r)).biUnion fun n =>
        s.image fun u => r i + digit p n u).card ≤ (high r + 1 - low r).toNat * (p - 1) := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← Int.card_Icc, ← hs, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ _ => Finset.card_image_le
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem digit_error {a : ℚ_[p]} (ha : a ≠ 0) :
    ∃ u : ZMod p, u ≠ 0 ∧ ‖a - digit p a.valuation u‖ < ‖a‖ := by
  let u := PadicInt.toZMod (angular a)
  have hu : ‖(angular a : ℚ_[p]) - (u.val : ℚ_[p])‖ < 1 := by
    have he : ‖angular a - (u.val : ℤ_[p])‖ < 1 := by
      rw [← Elliptic.Mixed.Isogeny.small_iff,map_sub,map_natCast,ZMod.natCast_zmod_val,
        sub_eq_zero]
    rwa [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at he
  refine ⟨u,angular_nonzero ha,?_⟩
  have hd : a - digit p a.valuation u =
      (p : ℚ_[p]) ^ a.valuation * ((angular a : ℚ_[p]) - u.val) := by
    change a - (p : ℚ_[p]) ^ a.valuation * u.val =
      (p : ℚ_[p]) ^ a.valuation * (a / (p : ℚ_[p]) ^ a.valuation - u.val)
    rw [mul_sub,mul_div_cancel₀ _ (zpow_ne_zero _ prime_ne)]
  rw [hd,norm_mul,Padic.norm_p_zpow,← Padic.norm_eq_zpow_neg_valuation ha]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hu

theorem valuation_order {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : a.valuation < b.valuation) : ‖b‖ < ‖a‖ := by
  rw [Padic.norm_eq_zpow_neg_valuation ha,Padic.norm_eq_zpow_neg_valuation hb]
  exact zpow_right_strictMono₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
    (neg_lt_neg hn)

/-- A sixth, marked leaf records the point relative to the five finite roots. -/
def marked (r : Fin 5 → ℚ_[p]) (x : ℚ_[p]) : Fin 6 → ℚ_[p] := Fin.cons x r

theorem same_tree (h : ∀ i, ‖x-y‖ < ‖x-r i‖) :
    clusterCuts (marked r x) = clusterCuts (marked r y) ∧ Tree (clusterCuts (marked r y)) := by
  have hc (i : Fin 5) : dist x (r i) = dist y (r i) := by
    have e := norm_dom (h i)
    rw [show x-r i-(x-y) = y-r i by ring] at e
    rw [dist_eq_norm,dist_eq_norm,e]
  have hd (i j : Fin 6) :
      dist (marked r x i) (marked r x j) = dist (marked r y i) (marked r y j) := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [marked,hc]
    rw [dist_comm,dist_comm _ y,hc]
  have he : properBalls (marked r x) = properBalls (marked r y) := by
    ext s
    simp only [proper_iff,branchBall,hd]
  exact ⟨by rw [clusterCuts,clusterCuts,he],cluster_tree _⟩

theorem nearby (hp : p ≠ 2) (hx : Factors r d x z) (h : ∀ i, ‖x-y‖ < ‖x-r i‖) :
    Factors r d y z := by
  refine ⟨hx.1,fun i _ => ?_⟩
  have hn := norm_pos_iff.mp ((norm_nonneg _).trans_lt (h i))
  have he := dominates hp (h i)
  rw [show x-r i-(x-y) = y-r i by ring] at he
  rw [hx.2 i (sub_ne_zero.mp hn),he]

theorem digit_sample (i : Fin 5) (hi : ∀ j, ‖x-r i‖ ≤ ‖x-r j‖) (hx : x ≠ r i)
    (hn : (x-r i).valuation ∈ Finset.Icc (low r) (high r)) :
    ∃ y ∈ tests r, ∀ j, ‖x-y‖ < ‖x-r j‖ := by
  obtain ⟨u,hu,h⟩ := digit_error (sub_ne_zero.mpr hx)
  refine ⟨r i + digit p (x-r i).valuation u,?_,fun j => ?_⟩
  · simp only [tests,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
      Finset.mem_image,Finset.mem_erase,and_true]
    exact .inr ⟨i,_,hn,u,hu,rfl⟩
  rw [← sub_sub]
  exact h.trans_le (hi j)

end TwistCompatibility.Genus2.PadicGeneral.Sampling
