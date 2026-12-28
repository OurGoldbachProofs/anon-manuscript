import VizingCartesianDominationSystems.VcdCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} {W : Type*}

noncomputable def select (S : Finset V) (p : V → Prop) : Finset V := by
  classical
  exact S.filter p

theorem selected {S : Finset V} {p : V → Prop} {x : V} :
    x ∈ select S p ↔ x ∈ S ∧ p x := by
  classical
  exact Finset.mem_filter

theorem split_card (S : Finset V) (p : V → Prop) :
    (select S p).card + (select S fun x => ¬ p x).card = S.card := by
  classical
  simp only [select]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  exact (Finset.sum_const_nat (m := 1) fun x _ => by by_cases h : p x <;> simp [h]).trans (Nat.mul_one _)

theorem sub_select (S : Finset V) (p : V → Prop) : select S p ⊆ S :=
  fun _ hx => (selected.mp hx).1

theorem count_swap (S : Finset V) (T : Finset W) (p : V → W → Prop) :
    ∑ x ∈ S, (select T (p x)).card = ∑ y ∈ T, (select S fun x => p x y).card := by
  classical
  simp only [select, Finset.card_filter]
  exact Finset.sum_comm

theorem const_sum (S : Finset V) (m : ℕ) : ∑ _x ∈ S, m = S.card * m :=
  Finset.sum_const_nat fun _ _ => rfl

theorem sum_part (S : Finset V) (p : V → Prop) (f : V → ℕ) :
    (∑ x ∈ select S p, f x) + (∑ x ∈ select S (fun y => ¬p y), f x) = ∑ x ∈ S, f x := by
  classical
  simp only [select, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : p x <;> simp [h]

theorem sum_fibers (S : Finset V) (T : Finset W) (f : V → W)
    (hf : ∀ x ∈ S, f x ∈ T) (w : V → ℕ) :
    ∑ y ∈ T, ∑ x ∈ select S (fun x => f x = y), w x = ∑ x ∈ S, w x := by
  classical
  exact Finset.sum_fiberwise_of_maps_to hf w

end VizingCartesianDominationSystems
