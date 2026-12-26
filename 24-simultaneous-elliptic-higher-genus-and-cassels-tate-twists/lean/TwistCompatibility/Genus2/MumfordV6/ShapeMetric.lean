import TwistCompatibility.Genus2.MumfordV6.ShapeOrder

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree

open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
local notation "I" => (Fin 5)
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {s t : Finset I}
variable {R S : ℝ} {i j a b : I}

def cluster (r : Fin 5 → ℚ_[p]) (s : Finset I) (R : ℝ) (a : I) : Finset I :=
  s.filter fun i => ‖r i-r a‖ < R

theorem cluster_mem (ha : a ∈ s) (hR : 0 < R) : a ∈ cluster r s R a :=
  Finset.mem_filter.mpr ⟨ha,by simpa⟩

theorem cluster_subset (r : Fin 5 → ℚ_[p]) (s : Finset I) (R : ℝ) (a : I) :
    cluster r s R a ⊆ s := Finset.filter_subset _ _

theorem cluster_bound (hi : i ∈ cluster r s R a) : ‖r i-r a‖ < R :=
  (Finset.mem_filter.mp hi).2

theorem cluster_far (hi : i ∉ cluster r s R a) (hs : i ∈ s) : R ≤ ‖r i-r a‖ :=
  le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨hs,h⟩)

theorem cluster_near (hi : i ∈ cluster r s R a) (hj : j ∈ cluster r s R a) :
    ‖r i-r j‖ < R := by
  rw [← sub_sub_sub_cancel_right (r i) (r j) (r a)]
  exact (Elliptic.Odd.norm_sub_le _ _).trans_lt (max_lt (cluster_bound hi) (cluster_bound hj))

theorem cluster_across (hi : i ∈ cluster r s R a) (hj : j ∉ cluster r s R a) (hs : j ∈ s) :
    R ≤ ‖r i-r j‖ := by
  have h := cluster_far hj hs
  have he := norm_dom ((cluster_bound hi).trans_le h)
  rw [sub_sub_sub_cancel_right] at he
  rw [norm_sub_rev,he]
  exact h

theorem cluster_disjoint (h : R ≤ ‖r a-r b‖) : Disjoint (cluster r s R a) (cluster r s R b) := by
  apply Finset.disjoint_left.mpr
  intro x ha hb
  apply h.not_gt
  rw [← sub_sub_sub_cancel_right (r a) (r b) (r x)]
  exact (Elliptic.Odd.norm_sub_le _ _).trans_lt
    (max_lt (by rw [norm_sub_rev]; exact cluster_bound ha)
      (by rw [norm_sub_rev]; exact cluster_bound hb))

theorem diameter (hr : Function.Injective r) (hs : 1 < s.card) :
    ∃ R : ℝ, 0 < R ∧ (∀ i ∈ s, ∀ j ∈ s, ‖r i-r j‖ ≤ R) ∧
      ∃ a ∈ s, ∃ b ∈ s, ‖r a-r b‖ = R := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hs
  obtain ⟨x,hx,h⟩ := Finset.exists_max_image (s ×ˢ s) (fun ij => ‖r ij.1-r ij.2‖)
    ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩⟩
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hx
  exact ⟨_,(norm_pos_iff.mpr (sub_ne_zero.mpr (hr.ne hij))).trans_le
    (h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)),fun u hu v hv =>
      h (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩),_,ha,_,hb,rfl⟩

theorem cluster_strict (ha : a ∈ s) (hb : b ∈ s) (h : ‖r a-r b‖ = R) (i : I) :
    (cluster r s R i).card < s.card := by
  by_contra! he
  have hh := Finset.eq_of_subset_of_card_le (cluster_subset _ _ _ _) he
  exact h.not_lt (cluster_near (hh.symm ▸ ha) (hh.symm ▸ hb))

def Method (p : ℕ) [Fact p.Prime] :=
  ∀ (s : Fin 5 → ℚ_[p]) (a : ℚ_[p]), Function.Injective s → a ≠ 0 →
    (One s ∨ Two s ∨ Three s) → 4 ≤ finrank F (image s a)

def Enough (r : Fin 5 → ℚ_[p]) : Prop := ∀ d : ℚ_[p], d ≠ 0 → 4 ≤ finrank F (image r d)

theorem ordered (L : Method p) (hr : Function.Injective r) (e : Equiv.Perm I)
    (h : One (r ∘ e) ∨ Two (r ∘ e) ∨ Three (r ∘ e)) : Enough r :=
  fun d hd => (L _ d (hr.comp e.injective) hd h).trans (rank_perm _ _ _)

theorem via_three (L : Method p) (hr : Function.Injective r) (hs : s.card = 3)
    (hn : ∀ i ∈ s, ∀ j ∈ s, ‖r i-r j‖ < R)
    (hf : ∀ i ∈ s, ∀ j ∉ s, R ≤ ‖r i-r j‖) : Enough r := by
  obtain ⟨e,h1,h2⟩ := order_three hs
  apply ordered L hr e
  refine .inr (.inr ?_)
  intro i hi j hj
  exact (hn _ (h1 i hi) _ (h1 0 (by decide))).trans_le (hf _ (h1 0 (by decide)) _ (h2 j hj))

theorem via_two (L : Method p) (hr : Function.Injective r) (hs : s.card = 2) (ht : t.card = 2)
    (hst : Disjoint s t) (hRS : R ≤ S)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, ‖r i-r j‖ < R)
    (h2 : ∀ i ∈ t, ∀ j ∈ t, ‖r i-r j‖ < R)
    (h3 : ∀ i ∈ s, ∀ j ∈ t, ‖r i-r j‖ = R)
    (h4 : ∀ i ∈ s ∪ t, ∀ j ∉ s ∪ t, ‖r i-r j‖ = S) : Enough r := by
  obtain ⟨e,he1,he2,he3⟩ := order_pairs hs ht hst
  apply ordered L hr e
  refine .inr (.inl ⟨R,S,hRS,h1 _ (he1 0 (by decide)) _ (he1 1 (by decide)),
    h2 _ (he2 2 (by decide) (by decide)) _ (he2 3 (by decide) (by decide)),?_,?_⟩)
  · intro i j hi hj hj'
    exact h3 _ (he1 i hi) _ (he2 j hj hj')
  intro i hi
  refine h4 _ (Finset.mem_union.mpr ?_) _ he3
  rcases lt_or_ge i.val 2 with h|h
  · exact .inl (he1 i h)
  exact .inr (he2 i h hi)

theorem via_one (L : Method p) (hr : Function.Injective r) (hs : s.card = 2)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, ‖r i-r j‖ < R)
    (h2 : ∀ i j : I, i ≠ j → j ∉ s → ‖r i-r j‖ = R) : Enough r := by
  obtain ⟨e,he1,he2⟩ := order_two hs
  apply ordered L hr e
  refine .inl ⟨R,h1 _ (he1 0 (by decide)) _ (he1 1 (by decide)),?_⟩
  intro i j hi hj
  exact h2 _ _ (e.injective.ne (ne_of_lt hi)) (he2 j hj)

end TwistCompatibility.Genus2.MumfordV6.Tree
