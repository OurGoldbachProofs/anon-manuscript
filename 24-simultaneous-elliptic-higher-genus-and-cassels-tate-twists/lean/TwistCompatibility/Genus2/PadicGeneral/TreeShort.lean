import TwistCompatibility.Genus2.PadicGeneral.TreeParity

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Sampling

open Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y w : ℚ_[p]} {z : Fin 5 → SC}

attribute [local irreducible] compressed

theorem compressed_choice (i : Fin 5) (n : ℤ) (hn : n ∈ levels r i) (hy : y ∈ choices w n) :
    r i + y ∈ compressed r w := by
  simp only [compressed,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Finset.mem_image]
  exact .inr ⟨i,n,hn,y,hy,rfl⟩

theorem exact_level (hp : p ≠ 2) (hx : Factors r d x z) (w : ℚ_[p]) (i : Fin 5)
    (hm : ∀ j, ‖x-r i‖ ≤ ‖x-r j‖) (hi : x ≠ r i)
    (hn : (x-r i).valuation ∈ levels r i) : ∃ y ∈ compressed r w, Factors r d y z := by
  obtain ⟨u,hu,h⟩ := digit_error (sub_ne_zero.mpr hi)
  refine ⟨_,compressed_choice i _ hn (y := digit p (x-r i).valuation u) ?_,nearby hp hx ?_⟩
  · simp only [choices,Finset.mem_union,Finset.mem_image,Finset.mem_erase,
      Finset.mem_univ,and_true]
    exact .inl ⟨u,hu,rfl⟩
  intro j
  rw [← sub_sub]
  exact h.trans_le (hm j)

theorem in_levels (r : Fin 5 → ℚ_[p]) {i j : Fin 5} (h : j ≠ i) :
    (r j-r i).valuation ∈ levels r i :=
  Finset.mem_image.mpr ⟨_,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩

/-- In an open edge the classification of all ten square-class bits requires
only the side of each branch point and the class of the chosen increment. -/
theorem move_level (hp : p ≠ 2) (hr : Function.Injective r) (hx : Factors r d x z) (i : Fin 5)
    (ha : ∀ j, x ≠ r j) (hy : y ≠ 0) (hc : cl y = cl (x-r i))
    (hn : ∀ m ∈ levels r i, m < (x-r i).valuation ∧ m < y.valuation ∨
      (x-r i).valuation < m ∧ y.valuation < m) :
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
  · rw [small_left hp (valuation_order ht hu h.1),small_left hp (valuation_order ht hy h.2)]
  rw [dominates hp (valuation_order hu ht h.1),dominates hp (valuation_order hy ht h.2),hc]

theorem short_sample (hp : p ≠ 2) (hr : Function.Injective r) (hw : ‖w‖ = 1)
    (hc : cl w = (0,1)) (hx : Factors r d x z) : z = 0 ∨ ∃ y ∈ compressed r w, Factors r d y z := by
  by_cases ha : ∀ j, x ≠ r j
  case neg =>
    push Not at ha
    obtain ⟨j,rfl⟩ := ha
    refine .inr ⟨_,?_,hx⟩
    simp only [compressed,Finset.mem_union,Finset.mem_image]
    exact .inl ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => ‖x-r j‖)
    Finset.univ_nonempty
  let n := (x-r i).valuation
  by_cases he : n ∈ levels r i
  · exact .inr (exact_level hp hx w i (fun j => hi j (Finset.mem_univ _)) (ha i) he)
  let s := (levels r i).filter fun k => k < n
  by_cases hs : s.Nonempty
  · obtain ⟨m,hm,hm'⟩ := Finset.exists_max_image s id hs
    obtain ⟨hn,hk⟩ := Finset.mem_filter.mp hm
    obtain ⟨y,hy,h0,hc',hl,ht⟩ := match_gap hw hc (sub_ne_zero.mpr (ha i)) hk
    refine .inr ⟨_,compressed_choice i _ hn hy,move_level hp hr hx i ha h0 hc' ?_⟩
    intro k hk'
    rcases lt_or_gt_of_ne (show k ≠ n from fun h => he (h ▸ hk')) with h|h
    · exact .inl ⟨h,lt_of_le_of_lt (hm' k (Finset.mem_filter.mpr ⟨hk',h⟩)) hl⟩
    exact .inr ⟨h,ht.trans_lt h⟩
  have hz (j : Fin 5) : z j = cl d + cl (x-r i) := by
    rw [hx.2 _ (ha j)]
    by_cases h : j = i
    · rw [h]
    have hj := in_levels r h
    have hu : n < (r j-r i).valuation := by
      refine lt_of_le_of_ne (le_of_not_gt fun h' => hs ⟨_,Finset.mem_filter.mpr ⟨hj,h'⟩⟩) ?_
      intro e
      exact he (e.symm ▸ hj)
    have ht := dominates hp (valuation_order (sub_ne_zero.mpr (ha i))
      (sub_ne_zero.mpr (hr.ne h)) hu)
    rw [sub_sub_sub_cancel_right] at ht
    rw [ht]
  have hh := hx.1
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,hz,twice] at hh
  exact .inl (funext fun j => (hz j).trans hh)

def compressedRows (r : Fin 5 → ℚ_[p]) (d w : ℚ_[p]) : Finset (Fin 5 → SC) :=
  ((compressed r w).filter (fun y => ∑ i, kummer r d y i = 0)).image (kummer r d)

attribute [local irreducible] compressedRows

theorem short_test (hp : p ≠ 2) (hr : Function.Injective r) (hw : ‖w‖ = 1)
    (hc : cl w = (0,1)) : z = 0 ∨ z ∈ rows r d ↔ z = 0 ∨ z ∈ compressedRows r d w := by
  rw [rows_iff hp]
  simp only [compressedRows,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact .inl h
    rcases short_sample hp hr hw hc h with he|⟨y,hy,ha⟩
    · exact .inl he
    have ht := unique hr ha
    exact .inr ⟨y,⟨hy,by rw [← ht]; exact ha.1⟩,ht.symm⟩
  rintro (h|⟨x,⟨_,ht⟩,rfl⟩)
  · exact .inl h
  refine .inr ⟨x,ht,fun i hi => ?_⟩
  rw [kummer,ite_eq_right hi]

theorem short_span (hp : p ≠ 2) (hr : Function.Injective r) (hw : ‖w‖ = 1)
    (hc : cl w = (0,1)) (d : ℚ_[p]) :
    image r d = Submodule.span (ZMod 2) (compressedRows r d w : Set (Fin 5 → SC)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    rcases (short_test hp hr hw hc).mp (.inr hz) with rfl | h
    · exact Submodule.zero_mem _
    exact Submodule.subset_span (show z ∈ (compressedRows r d w : Set (Fin 5 → SC)) from h)
  apply Submodule.span_le.mpr
  intro z hz
  rcases (short_test hp hr hw hc).mpr (.inr hz) with rfl | h
  · exact Submodule.zero_mem _
  exact Submodule.subset_span h

theorem bounded_search (hp : p ≠ 2) (hr : Function.Injective r) :
    ∃ w, (compressed r w).card ≤ 5 + 20 * (p-1+4) ∧
      ∀ d, image r d = Submodule.span (ZMod 2) (compressedRows r d w : Set (Fin 5 → SC)) := by
  obtain ⟨w,hn,he⟩ := nonsquare_unit (p := p) hp
  exact ⟨w,compressed_count _ _,short_span hp hr (unit_norm hn) he⟩

end TwistCompatibility.Genus2.PadicGeneral.Sampling
