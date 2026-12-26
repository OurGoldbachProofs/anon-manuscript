import TwistCompatibility.Genus2.DyadicH.Digits

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.Sampling
open Elliptic.DyadicPadic
local notation "𝔽" => ZMod 2
variable {r : Fin 5 → ℚ_[2]} {d x y : ℚ_[2]} {z : Fin 5 → Cl2}

open scoped Classical
open PadicGeneral.Sampling (levels in_levels)

/-- At most seven depths and four unit classes per ordered pair of roots. -/
def choices (n : ℤ) : Finset ℚ_[2] :=
  (Finset.Icc (n-2) (n+4)).biUnion fun m => units.image (digit m)

def tests (r : Fin 5 → ℚ_[2]) : Finset ℚ_[2] :=
  Finset.univ.image r ∪ Finset.univ.biUnion fun i =>
    (levels r i).biUnion fun n => (choices n).image (r i + ·)

theorem choices_count (n : ℤ) : (choices n).card ≤ 28 := by
  refine Finset.card_biUnion_le.trans ?_
  have hk : (Finset.Icc (n-2) (n+4)).card = 7 := by rw [Int.card_Icc]; omega
  apply le_trans (b := ∑ _ ∈ Finset.Icc (n-2) (n+4), units.card)
  · exact Finset.sum_le_sum fun _ _ => Finset.card_image_le
  rw [Finset.sum_const,hk]
  decide +kernel

theorem tests_count (r : Fin 5 → ℚ_[2]) :
    (tests r).card ≤ 565 := by
  change (tests r).card ≤ 5 + 20 * 28
  have ht (i : Fin 5) : (levels r i).card ≤ 4 :=
    Finset.card_image_le.trans (by simp)
  have hu (i : Fin 5) :
      ((levels r i).biUnion fun n => (choices n).image (r i + ·)).card ≤ 4 * 28 := by
    refine Finset.card_biUnion_le.trans ?_
    apply le_trans (b := ∑ _ ∈ levels r i, 28)
    · exact Finset.sum_le_sum fun n _ => Finset.card_image_le.trans (choices_count n)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (ht i)
  unfold tests
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa using (Finset.card_image_le (s := Finset.univ) (f := r))
  refine Finset.card_biUnion_le.trans ?_
  have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc] at hk
  exact hk


attribute [local irreducible] tests

theorem test_mem (i : Fin 5) {n m : ℤ} (hn : n ∈ levels r i) (hm : n-2 ≤ m ∧ m ≤ n+4)
    {b : ZMod 8} (hb : b ∈ units) : r i + digit m b ∈ tests r := by
  simp only [tests,choices,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Finset.mem_image]
  exact .inr ⟨i,n,hn,_,⟨m,Finset.mem_Icc.mpr hm,b,hb,rfl⟩,rfl⟩

theorem at_level (hx : Factors r d x z) (i : Fin 5)
    (hm : ∀ j, ‖x-r i‖ ≤ ‖x-r j‖) (hi : x ≠ r i) {n : ℤ}
    (hn : n ∈ levels r i) (he : n-2 ≤ (x-r i).valuation ∧ (x-r i).valuation ≤ n+4) :
    ∃ y ∈ tests r, Factors r d y z := by
  obtain ⟨b,hb,ht,_⟩ := representative (sub_ne_zero.mpr hi)
  refine ⟨_,test_mem i hn he hb,hx.1,fun j _ => ?_⟩
  have hj := norm_pos_iff.mp ((norm_pos_iff.mpr (sub_ne_zero.mpr hi)).trans_le (hm j))
  have h := perturb hj (ht.trans (mul_le_mul_of_nonneg_right (hm j) (by positivity)))
  rw [show x-r j - (x-r i - digit (x-r i).valuation b) =
    r i + digit (x-r i).valuation b - r j by ring] at h
  rw [hx.2 j (sub_ne_zero.mp hj),h]

theorem move_level (hr : Function.Injective r) (hx : Factors r d x z) (i : Fin 5)
    (ha : ∀ j, x ≠ r j) (hy : y ≠ 0) (hc : cl2 y = cl2 (x-r i))
    (hn : ∀ m ∈ levels r i, m+3 ≤ (x-r i).valuation ∧ m+3 ≤ y.valuation ∨
      (x-r i).valuation+3 ≤ m ∧ y.valuation+3 ≤ m) :
    Factors r d (r i+y) z := by
  refine ⟨hx.1,fun j _ => ?_⟩
  rw [hx.2 _ (ha j)]
  by_cases he : j = i
  · rw [he,add_sub_cancel_left,hc]
  have ht := sub_ne_zero.mpr (hr.ne he)
  have hu := sub_ne_zero.mpr (ha i)
  rw [show r i + y - r j = y - (r j - r i) by ring,
    show x - r j = x - r i - (r j - r i) by ring]
  rcases hn _ (in_levels r he) with h|h
  · rw [small_left hu ht h.1,small_left hy ht h.2]
  rw [dominates hu ht h.1,dominates hy ht h.2,hc]


theorem sample (hr : Function.Injective r) (hx : Factors r d x z) :
    z = 0 ∨ ∃ y ∈ tests r, Factors r d y z := by
  by_cases ha : ∀ j, x ≠ r j
  case neg =>
    push Not at ha
    obtain ⟨j,rfl⟩ := ha
    refine .inr ⟨_,?_,hx⟩
    simp only [tests,Finset.mem_union,Finset.mem_image]
    exact .inl ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => ‖x-r j‖)
    Finset.univ_nonempty
  let n := (x-r i).valuation
  by_cases he : ∃ k ∈ levels r i, k-2 ≤ n ∧ n ≤ k+4
  · obtain ⟨k,hk,hb⟩ := he
    exact .inr (at_level hx i (fun j => hi j (Finset.mem_univ _)) (ha i) hk hb)
  have bound (k : ℤ) (hk : k ∈ levels r i) : k+5 ≤ n ∨ n+3 ≤ k := by
    have hh : ¬(k-2 ≤ n ∧ n ≤ k+4) := fun hb => he ⟨k,hk,hb⟩
    omega
  let s := (levels r i).filter fun k => k < n
  by_cases hs : s.Nonempty
  · obtain ⟨m,hm,hm'⟩ := Finset.exists_max_image s id hs
    obtain ⟨hn,hk⟩ := Finset.mem_filter.mp hm
    have hb := bound m hn
    obtain ⟨a,hl,hu,he'⟩ : ∃ a : ℤ, m+3 ≤ a ∧ a ≤ m+4 ∧ 2 ∣ n-a := by
      by_cases hp : 2 ∣ n-(m+3)
      · exact ⟨m+3,le_rfl,by omega,hp⟩
      exact ⟨m+4,by omega,le_rfl,by omega⟩
    obtain ⟨b,hu',h0,hv,hc⟩ := digit_match (sub_ne_zero.mpr (ha i)) a he'
    refine .inr ⟨_,test_mem i hn ⟨by omega,hu⟩ hu',move_level hr hx i ha h0 hc ?_⟩
    intro k hk'
    rw [hv]
    rcases bound k hk' with h|h
    · have hm'' : k ≤ m := hm' k (Finset.mem_filter.mpr ⟨hk',by omega⟩)
      exact .inl ⟨by change k+3 ≤ n; omega,by omega⟩
    exact .inr ⟨h,by omega⟩
  have hz (j : Fin 5) : z j = cl2 d + cl2 (x-r i) := by
    rw [hx.2 _ (ha j)]
    by_cases h : j = i
    · rw [h]
    have hj := in_levels r h
    have hu : n+3 ≤ (r j-r i).valuation := (bound _ hj).resolve_left
      (fun h' => hs ⟨_,Finset.mem_filter.mpr ⟨hj,by omega⟩⟩)
    have ht := dominates (sub_ne_zero.mpr (ha i)) (sub_ne_zero.mpr (hr.ne h)) hu
    rw [sub_sub_sub_cancel_right] at ht
    rw [ht]
  have hh := hx.1
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,hz,twice] at hh
  exact .inl (funext fun j => (hz j).trans hh)

/-- The filter tests the five square classes, including the replaced entry at a root. -/
def generators (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) : Finset (Fin 5 → Cl2) :=
  ((tests r).filter (fun x => ∑ i, kummer r d x i = 0)).image (kummer r d)

attribute [local irreducible] generators

theorem mem_generators (hr : Function.Injective r) :
    z ∈ generators r d ↔ ∃ x ∈ tests r, Factors r d x z := by
  simp only [generators,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    refine ⟨x,hx,h,fun i hi => ?_⟩
    rw [kummer,ite_eq_right hi]
  rintro ⟨x,hx,h⟩
  have e := unique hr h
  exact ⟨x,⟨hx,by rw [← e]; exact h.1⟩,e.symm⟩

theorem point_test (hr : Function.Injective r) :
    z = 0 ∨ z ∈ rows r d ↔ z = 0 ∨ z ∈ generators r d := by
  rw [rows_iff,mem_generators hr]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact .inl h
    exact sample hr h
  exact Or.imp_right fun ⟨x,_,h⟩ => ⟨x,h⟩

/-- Exact span, for every collision tree and both parities of the leading coefficient. -/
theorem exact_span (hr : Function.Injective r) (d : ℚ_[2]) :
    image r d = Submodule.span (ZMod 2) (generators r d : Set (Fin 5 → Cl2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    rcases (point_test hr).mp (.inr hz) with rfl | h
    · exact Submodule.zero_mem _
    exact Submodule.subset_span (show z ∈ (generators r d : Set (Fin 5 → Cl2)) from h)
  apply Submodule.span_le.mpr
  intro z hz
  rcases (point_test hr).mpr (.inr hz) with rfl | h
  · exact Submodule.zero_mem _
  exact Submodule.subset_span h


theorem exact_range (hr : Function.Injective r) (hd : d ≠ 0) :
    z ∈ Set.range (kummerMap r d) ↔ z = 0 ∨ z ∈ generators r d := by
  rw [range_iff hr hd,point_test hr]

end TwistCompatibility.Genus2.DyadicH.Sampling
