import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewSequence
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {V E R : Type} {m d : ℕ} [CommRing R] (J : Slots m ≃ V) (I : Sign.Flags E V d)
  [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

omit [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem sequence_product (s : Sign.Matching I) (σ : Equiv.Perm (Fin m)) (w : E → R) :
    (∏ i, w (sequence J I (s,σ) i)) = ∏ e ∈ s.val, w e := by
  rw [Finset.prod_subtype s.val (p := fun e => e ∈ s.val) (fun _ => Iff.rfl) w]
  exact (σ.trans (Sign.enumerate J s.property)).prod_comp (fun e => w e.val)

/-- Only enumerations of perfect matchings survive. Each has m! orders and
2^m orientations, all with the same contribution. -/
theorem raw_weighted (w : E → R) :
    raw (incidence (target J I) w) = (2 ^ m * (m.factorial : R)) *
      ∑ s : Sign.Matching I, Sign.signIn R (Sign.pfSign J s.property) * ∏ e ∈ s.val, w e := by
  rw [raw_incidence]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (sequence J I)))
    (f := fun r => parityOf R (endpoints (target J I) r) * ∏ i, w (r i)) ?_,
    Finset.sum_image (sequence_inj J I).injOn]
  · rw [Fintype.sum_prod_type]
    simp only [sequence_sign, sequence_product, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
  intro r _ hr
  have hn : ¬ Function.Bijective (endpoints (target J I) r) := by
    intro he
    obtain ⟨z,hz⟩ := in_sequence J I r he
    exact hr (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,hz⟩)
  rw [parity_of_bad _ hn, zero_mul]

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem incidence_alt (w : E → R) : Alternating (incidence (target J I) w) := by
  constructor
  · intro x
    rw [incidence, Matrix.of_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Fintype.sum_bool]
    simp [eps, and_comm]
    split <;> simp
  intro x y
  simp only [incidence, Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp [eps, and_comm, add_comm]
  split_ifs <;> simp

end Lec.Skew

