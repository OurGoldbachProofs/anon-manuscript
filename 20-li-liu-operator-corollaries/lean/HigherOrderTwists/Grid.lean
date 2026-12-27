import HigherOrderTwists.RankOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

open Finset
variable {R D : Type} [CommRing R]

/-- No cancellation of a possibly nonunit slope. -/
theorem two_failures (z a b x y : R) (hx : z ∣ a + x*b) (hy : z ∣ a + y*b)
    (h : IsUnit (x-y)) : ∀ t, z ∣ a + t*b := by
  have hb : z ∣ b := h.dvd_mul_left.mp (by
    rw [sub_mul, ← add_sub_add_left_eq_sub (x*b) (y*b) a]
    exact dvd_sub hx hy)
  have ha := dvd_sub hx (dvd_mul_of_dvd_right hb x)
  rw [add_sub_cancel_right] at ha
  exact fun t => dvd_add ha (dvd_mul_of_dvd_right hb t)

def Separated (s : Finset D) (x : D → R) (b : ℕ) : Prop :=
  ∀ t : Finset D, t ⊆ s → (∀ i ∈ t, ∀ j ∈ t, ¬ IsUnit (x i - x j)) → t.card ≤ b

theorem good_digit (s : Finset D) (x : D → R) {B : ℕ} (sep : Separated s x B)
    (z a b t : R) (ok : ¬ z ∣ a + t*b) :
    ∃ g : Finset D, s.card - B ≤ g.card ∧ ∀ i ∈ g, i ∈ s ∧ ¬ z ∣ a + x i*b := by
  classical
  let P := fun i => z ∣ a + x i*b
  have he := sep (s.filter P) (filter_subset _ _) (by
    intro i hi j hj hij
    exact ok (two_failures z a b _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij t))
  refine ⟨s.filter (fun i => ¬ P i), ?_, fun i h => mem_filter.mp h⟩
  have := card_filter_add_card_filter_not (s := s) P
  omega

theorem branch {g : Finset D} {m : ℕ} {P : D → List D → Prop}
    (hs : ∀ i ∈ g, ∃ t : Finset (List D), m ≤ t.card ∧ ∀ v ∈ t, P i v) :
    ∃ L : Finset (List D), g.card*m ≤ L.card ∧
      ∀ v ∈ L, ∃ i ∈ g, ∃ w, v = i :: w ∧ P i w := by
  classical
  have he (i : D) : ∃ t : Finset (List D), i ∈ g → m ≤ t.card ∧ ∀ v ∈ t, P i v := by
    by_cases hi : i ∈ g
    · obtain ⟨t,h⟩ := hs i hi
      exact ⟨t,fun _ => h⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose t ht using he
  let f := fun i => (t i).image (List.cons i)
  refine ⟨g.biUnion f, ?_, ?_⟩
  · rw [card_biUnion]
    · rw [← sum_const_nat (s := g) (f := fun _ => m) (fun _ _ => rfl)]
      apply sum_le_sum
      intro i hi
      unfold f
      rw [card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)]
      exact (ht i hi).1
    · intro i _ j _ h
      apply disjoint_left.mpr
      intro v hi hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,e⟩ := mem_image.mp hj
      exact h (List.cons.inj e.symm).1
  · intro v hv
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact ⟨i,hi,w,rfl,(ht i hi).2 w hw⟩

end HigherOrderTwists
