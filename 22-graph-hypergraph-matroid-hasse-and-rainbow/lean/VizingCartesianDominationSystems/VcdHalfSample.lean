import VizingCartesianDominationSystems.VcdBilling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*}

theorem sample_empty (S T : Finset V) (ht : T ⊆ S) :
    (select S.powerset (fun A => ¬ ∃ y ∈ A, y ∈ T)).card * 2^T.card = S.powerset.card := by
  classical
  have e : select S.powerset (fun A => ¬ ∃ y ∈ A, y ∈ T) = (S \ T).powerset := by
    ext A
    simp only [selected, Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff]
    grind
  rw [e, Finset.card_powerset, Finset.card_powerset, ← pow_add,
    Finset.card_sdiff_add_card_eq_card ht]

theorem half_single (S : Finset V) (x : V) (hx : x ∈ S) :
    2 * (select S.powerset (fun A => x ∈ A)).card = S.powerset.card := by
  have e := sample_empty S {x} (Finset.singleton_subset_iff.mpr hx)
  simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, exists_eq_right] at e
  have := split_card S.powerset (fun A => x ∈ A)
  omega

theorem sum_select (S : Finset V) (T : Finset W) (p : V → W → Prop) (f : W → ℕ) :
    (∑ x ∈ S, ∑ y ∈ select T (p x), f y) =
      ∑ y ∈ T, (select S fun x => p x y).card * f y := by
  classical
  simp only [select, Finset.sum_filter, Finset.card_filter, Finset.sum_mul, ite_mul,
    one_mul, zero_mul]
  exact Finset.sum_comm

theorem half_sum (S : Finset V) (f : V → ℕ) :
    2 * (∑ A ∈ S.powerset, ∑ x ∈ A, f x) = S.powerset.card * ∑ x ∈ S, f x := by
  have e : (∑ A ∈ S.powerset, ∑ x ∈ A, f x) =
      ∑ A ∈ S.powerset, ∑ x ∈ select S (· ∈ A), f x := by
    refine Finset.sum_congr rfl fun A ha => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    exact Iff.symm (selected.trans ⟨And.right,fun h => ⟨Finset.mem_powerset.mp ha h,h⟩⟩)
  rw [e, sum_select S.powerset S (fun A x => x ∈ A), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [← Nat.mul_assoc, half_single S x hx]

theorem half_size (S : Finset V) :
    2 * (∑ A ∈ S.powerset, A.card) = S.powerset.card * S.card := by
  simpa only [const_sum, Nat.mul_one] using half_sum S (fun _ => 1)

end VizingCartesianDominationSystems
