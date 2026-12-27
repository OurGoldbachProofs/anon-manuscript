import TutteFlowBoundaryPotentialSystems.TfbReceipts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Block

variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Network V E} {X : Finset V} {K : ℕ}

variable [Fintype V] [DecidableEq E] {I : Type} (R : Region G X K) (p : ↥(high G X) → I)

variable [Fintype I]

theorem pay_bundle (P : Many p) (B : Tariff K) (j : Obj G X) :
    (∑ e ∈ bundle G X j, pay R p e) ≤
    credit R p B j + factor R p * (∑ e ∈ bundle G X j, (extra G B e : ℚ)) := by
  cases j with
  | inl e => simpa only [bundle,Sum.elim_inl,Finset.sum_singleton] using pay_ordinary R p P B e
  | inr s =>
    exact (pay_star R p P B s).trans (le_add_of_nonneg_right (mul_nonneg (factor_nn R p)
      (Finset.sum_nonneg fun e _ => by exact_mod_cast B.taxPos (deg G (G.src e)) (deg G (G.tgt e)))))

theorem interior_bill (P : Many p) (B : Tariff K) :
    ∑ e ∈ spanEdges G X, pay R p e ≤
      (crossings (pins R) p : ℚ) * B.unit +
      factor R p * (∑ e ∈ spanEdges G X, (extra G B e : ℚ)) := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => pay_bundle R p P B j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← bundle_sum R,← bundle_sum R] at h
  have cr : ∑ j, credit R p B j = (crossings (pins R) p : ℚ) * B.unit := by
    simp [credit,← Finset.sum_filter,crossings]
  rwa [cr] at h

theorem collect :
    (∑ e ∈ spanEdges G X, pay R p e) + ∑ e ∈ rim G X, pay R p e =
    ∑ i, ((rim G (part R p i)).card : ℚ) * rate R p i := by
  have d : Disjoint (spanEdges G X) (rim G X) := by
    rw [Finset.disjoint_left]
    intro e he hn
    exact border.mp hn (iff_of_true (inner.mp he).1 (inner.mp he).2.1)
  rw [← Finset.sum_union d]
  have all : ∑ e ∈ spanEdges G X ∪ rim G X, pay R p e = ∑ e, pay R p e := by
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ hn => pay_off R p fun i h => ?_
    have := sub R p i
    simp only [Finset.mem_union,border,inner] at h hn
    grind
  rw [all]
  unfold pay
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem assessed (P : Many p) :
    (∑ e ∈ spanEdges G X, pay R p e) + ∑ e ∈ rim G X, pay R p e =
      ((Fintype.card I : ℚ) - 1 + factor R p) * 58140 := by
  classical
  rw [collect R p]
  unfold factor
  split
  next ex =>
    obtain ⟨i,hi⟩ := ex
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),rate_off R p hi, mul_zero,add_zero]
    have hz (j : I) (hj : j ∈ Finset.univ.erase i) :=
      rate_total R p P j fun h => (Finset.mem_erase.mp hj).1 (unique_exception R p h hi)
    rw [Finset.sum_congr rfl hz,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,nsmul_eq_mul,Nat.cast_sub (by have := P.size; omega)]
    simp
  next ex =>
    have hz (i : I) (_ : i ∈ Finset.univ) := rate_total R p P i fun h => ex ⟨i,h⟩
    rw [Finset.sum_congr rfl hz]
    simp

def expenses (G : Network V E) (X : Finset V) (B : Tariff K) : ℤ :=
  (∑ e ∈ spanEdges G X, extra G B e) + B.loss * (rim G X).card

theorem balance (P : Many p) (B : Tariff K) :
    ((Fintype.card I : ℚ) - 1 + factor R p) * 58140 ≤
    (crossings (pins R) p : ℚ) * B.unit + factor R p * expenses G X B := by
  rw [← assessed R p P]
  have h := Finset.sum_le_sum (s := rim G X) fun _ he => pay_rim R p P B he
  rw [Finset.sum_const,nsmul_eq_mul] at h
  refine (add_le_add (interior_bill R p P B) h).trans_eq ?_
  unfold expenses
  push_cast
  ring

theorem sufficient (P : Many p) (B : Tariff K) (cost : expenses G X B < 58140 + B.unit) :
    B.trees * (Fintype.card I - 1) ≤ crossings (pins R) p := by
  have eq : (B.unit : ℚ) * B.trees = 58140 := by exact_mod_cast B.budget
  have sc : (14535 : ℚ) ≤ B.unit := by exact_mod_cast B.scale
  have co : (expenses G X B : ℚ) < 58140 + B.unit := by exact_mod_cast cost
  have h := balance R p P B
  by_contra! fail
  have too : (crossings (pins R) p : ℚ) + 1 ≤ B.trees * ((Fintype.card I:ℚ) - 1) := by
    have q : 1 ≤ Fintype.card I := by have := P.size; omega
    have w : ((crossings (pins R) p + 1 : ℕ) : ℚ) ≤ (↑(B.trees * (Fintype.card I - 1) : ℕ) : ℚ) :=
      by exact_mod_cast fail
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub q,Nat.cast_one] at w
    exact w
  have z := mul_le_mul_of_nonneg_right too (by linarith only [sc] : (0:ℚ) ≤ B.unit)
  have g := congrArg (fun u : ℚ => u * ((Fintype.card I : ℚ) - 1)) eq
  unfold factor at h
  split at h <;> linarith only [sc,co,z,h,g]

theorem charged (B : Tariff K) (cost : expenses G X B < 58140 + B.unit) :
    PartitionBound (pins R) B.trees := by
  intro J inst f onto
  by_cases big : 2 ≤ Fintype.card J
  · exact sufficient R f ⟨onto,big⟩ B cost
  rw [show Fintype.card J - 1 = 0 by omega, Nat.mul_zero]
  exact Nat.zero_le _

end Tfb.Block
