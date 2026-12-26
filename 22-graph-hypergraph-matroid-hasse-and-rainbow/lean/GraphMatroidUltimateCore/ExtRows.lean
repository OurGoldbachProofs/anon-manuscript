import GraphMatroidUltimateCore.ExtCut

/-!
Rows in the determinant product. Products below are ordered lists in the actual
exterior algebra. Each factor is central, so changes of order are harmless.
-/

noncomputable section

namespace GraphMatroidUltimate

open ExteriorAlgebra

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The factor for a single matrix entry, with the scalar absorbed by the second vector. -/
def extFactor (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (r v : V) : ExteriorAlgebra R V := 1 + ι R r * ι R v

theorem extFactor_smul (r v : V) (t : R) :
    extFactor R r (t • v) = 1 + t • (ι R r * ι R v) := by
  rw [extFactor, map_smul, mul_smul_comm]

theorem extFactor_central (r v : V) (x : ExteriorAlgebra R V) :
    Commute (extFactor R r v) x := by
  refine (Commute.one_left _).add_left ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap t => exact (Algebra.commutes t _).symm
  | ι w =>
    change ι R r * ι R v * ι R w = ι R w * (ι R r * ι R v)
    rw [mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w), mul_neg,
      ← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap r w), neg_mul, neg_neg, mul_assoc]
  | mul _ _ h k => exact h.mul_right k
  | add _ _ h k => exact h.add_right k

theorem extFactor_merge (r v w : V) :
    extFactor R r v * extFactor R r w = extFactor R r (v + w) := by
  have hz : ι R r * ι R v * (ι R r * ι R w) = 0 := by
    rw [← mul_assoc, mul_assoc (ι R r) (ι R v) (ι R r),
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap v r), mul_neg, ← mul_assoc, ι_sq_zero,
      zero_mul, neg_zero, zero_mul]
  rw [extFactor, extFactor, extFactor, add_mul, one_mul, mul_add, mul_one, hz,
    add_zero, map_add, mul_add, add_assoc, add_comm (ι R r * ι R w)]

theorem extFactor_row (r : V) (v : I → V) (l : List I) :
    (l.map fun j => extFactor R r (v j)).prod = extFactor R r (l.map v).sum := by
  induction l with
  | nil => simp [extFactor]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, extFactor_merge, List.map_cons, List.sum_cons]

theorem extCut_through_factor (d : Module.Dual R V) (u v : V)
    (hu : d u = 0) (hv : d v = 0) (x : ExteriorAlgebra R V) :
    extCut d (extFactor R u v * x) = extFactor R u v * extCut d x := by
  rw [extFactor, add_mul, one_mul, mul_assoc, map_add, extCut_gen, hu, zero_smul,
    zero_sub, extCut_gen, hv, zero_smul, zero_sub, mul_neg, neg_neg, add_mul, one_mul, mul_assoc]

theorem extCut_past_rows (d : Module.Dual R V) (u v : I → V) (l : List I)
    (h : ∀ i ∈ l, d (u i) = 0 ∧ d (v i) = 0) :
    extCut d (l.map fun i => extFactor R (u i) (v i)).prod = 0 := by
  induction l with
  | nil => exact CliffordAlgebra.contractLeft_one _ _
  | cons i l ih =>
    obtain ⟨hi, hi'⟩ := h i List.mem_cons_self
    rw [List.map_cons, List.prod_cons, extCut_through_factor d _ _ hi hi',
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), mul_zero]

theorem extCut_current_row (d : Module.Dual R V) (u v : V) (x : ExteriorAlgebra R V)
    (hu : d u = 1) (hv : d v = 0) (hx : extCut d x = 0) :
    extCut d (extFactor R u v * x) = ι R v * x := by
  rw [extFactor, add_mul, one_mul, mul_assoc, map_add, hx, zero_add, extCut_gen,
    hu, one_smul, extCut_gen, hv, zero_smul, hx, mul_zero, sub_zero, mul_zero, sub_zero]

/-- Each row contributes its second vector, and crossing the remaining cuts gives the sign. -/
theorem extSweep_rows (a : I → Module.Dual R V) (u v : I → V)
    (hu : ∀ i, a i (u i) = 1) (ho : ∀ i j, i ≠ j → a i (u j) = 0)
    (hv : ∀ i j, a i (v j) = 0) (l : List I) (hl : l.Nodup) :
    extSweep a l (l.map fun i => extFactor R (u i) (v i)).prod =
      ((-1 : R) ^ l.length.choose 2) • (l.map fun i => ι R (v i)).prod := by
  induction l with
  | nil => simp [extSweep]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hz := extCut_past_rows (a i) u v l
      (fun j hj => ⟨ho i j (fun e => hi (e ▸ hj)), hv i j⟩)
    rw [List.map_cons, List.prod_cons, extSweep_cons, extCut_current_row _ _ _ _ (hu i) (hv i i) hz,
      extSweep_cross _ _ _ (fun j _ => hv j i), ih hl, mul_smul_comm, smul_smul, ← pow_add,
      List.map_cons, List.prod_cons, List.length_cons, Nat.choose_succ_succ _ 1, Nat.choose_one_right]

end GraphMatroidUltimate
