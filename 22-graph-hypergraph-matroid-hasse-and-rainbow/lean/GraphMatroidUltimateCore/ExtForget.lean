import GraphMatroidUltimateCore.ExtDet

/-!
Forgetting and joining branch values. The disjointness test concerns only indices,
not assigned field values. No inverse or nonzero matrix entry is needed.
-/

noncomputable section

namespace GraphMatroidUltimate

open ExteriorAlgebra

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem extPaired_append (a b : I → Module.Dual R V) (l k : List I) (x : ExteriorAlgebra R V) :
    extPaired a b (l ++ k) x = extPaired a b k (extPaired a b l x) := by
  induction l generalizing x with
  | nil => simp [extPaired]
  | cons i l ih =>
    rw [List.cons_append, extPaired, LinearMap.comp_apply, ih, extPaired,
      LinearMap.comp_apply]

theorem extCut_paired (d : Module.Dual R V) (a b : I → Module.Dual R V)
    (l : List I) (x : ExteriorAlgebra R V) :
    extCut d (extPaired a b l x) = extPaired a b l (extCut d x) := by
  induction l generalizing x with
  | nil => simp [extPaired]
  | cons i l ih =>
    rw [extPaired, LinearMap.comp_apply, ih, LinearMap.comp_apply,
      extForget, LinearMap.comp_apply, LinearMap.comp_apply, CliffordAlgebra.contractLeft_comm d,
      CliffordAlgebra.contractLeft_comm d, map_neg, map_neg, map_neg, neg_neg]

theorem extCut_mul_absent (d : Module.Dual R V) (x y : ExteriorAlgebra R V)
    (hy : extCut d y = 0) : extCut d (x * y) = extCut d x * y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap_mul, hy, mul_zero,
      CliffordAlgebra.contractLeft_algebraMap, zero_mul]
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]
  | ι_mul x v hx =>
    rw [mul_assoc, extCut_gen, hx, extCut_gen, sub_mul, smul_mul_assoc, mul_assoc]

theorem extPaired_mul_absent (a b : I → Module.Dual R V) (l : List I) (x y : ExteriorAlgebra R V)
    (hy : ∀ i ∈ l, extCut (a i) y = 0 ∧ extCut (b i) y = 0) :
    extPaired a b l (x * y) = extPaired a b l x * y := by
  induction l generalizing x with
  | nil => simp [extPaired]
  | cons i l ih =>
    obtain ⟨⟨ha, hb⟩, h⟩ := List.forall_mem_cons.mp hy
    rw [extPaired, LinearMap.comp_apply, LinearMap.comp_apply, extForget, LinearMap.comp_apply,
      extCut_mul_absent _ _ _ ha, extCut_mul_absent _ _ _ hb, ih _ h, LinearMap.comp_apply]

variable {n : ℕ}

theorem extEntries_central (M : Matrix (Fin n) (Fin n) R) (l : List (Fin n × Fin n))
    (x : ExteriorAlgebra R (ExtSpace R n)) : Commute (extEntries M l) x := by
  rw [extEntries_factors]
  apply Commute.list_prod_left
  intro y hy
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
  exact extFactor_central _ _ _

/-- No entry in a second branch touches any switch forgotten in the first. -/
def extAway (f : List (Fin n)) (k : List (Fin n × Fin n)) : Prop :=
  ∀ i ∈ f, ∀ e ∈ k, i ≠ e.1 ∧ i ≠ e.2

theorem extAway_cuts (M : Matrix (Fin n) (Fin n) R)
    {f : List (Fin n)} {k : List (Fin n × Fin n)} (hk : extAway f k) (i : Fin n) (hi : i ∈ f) :
    extCut (extRowDual R i) (extEntries M k) = 0 ∧
      extCut (extCoDual R i) (extEntries M k) = 0 := by
  rw [extEntries_factors]
  constructor
  · refine extCut_past_rows (extRowDual R i) (fun e : Fin n × Fin n => extRow R e.1)
      (fun e => M e.1 e.2 • extCo R e.2) k ?_
    intro e he
    refine ⟨extRowDual_ne R _ _ (hk i hi e he).1, ?_⟩
    rw [map_smul, show extRowDual R i (extCo R e.2) = 0 from rfl, smul_zero]
  · refine extCut_past_rows (extCoDual R i) (fun e : Fin n × Fin n => extRow R e.1)
      (fun e => M e.1 e.2 • extCo R e.2) k ?_
    intro e he
    refine ⟨rfl, ?_⟩
    rw [map_smul, extCoDual_ne R _ _ (hk i hi e he).2, smul_zero]

/-- At a join, extracting private pairs inside each branch commutes with multiplication. -/
theorem extJoin (M : Matrix (Fin n) (Fin n) R)
    {f g : List (Fin n)} {l k : List (Fin n × Fin n)} (hk : extAway f k) (hl : extAway g l) :
    extPaired (extRowDual R) (extCoDual R) (g ++ f) (extEntries M (l ++ k)) =
      extPaired (extRowDual R) (extCoDual R) f (extEntries M l) *
      extPaired (extRowDual R) (extCoDual R) g (extEntries M k) := by
  rw [extEntries_append, extPaired_append, (extEntries_central M l _).eq,
    extPaired_mul_absent _ _ g _ _ (extAway_cuts M hl), ← (extEntries_central M l _).eq]
  apply extPaired_mul_absent
  intro i hi
  obtain ⟨ha, hb⟩ := extAway_cuts M hk i hi
  rw [extCut_paired, extCut_paired, ha, hb, map_zero]
  exact ⟨rfl, rfl⟩

/-- One forgotten switch can be contracted before the untouched entries are multiplied. -/
theorem extForget_before (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) (x : ExteriorAlgebra R (ExtSpace R n)) (k : List (Fin n × Fin n))
    (hk : ∀ e ∈ k, i ≠ e.1 ∧ i ≠ e.2) :
    extForget (extRowDual R i) (extCoDual R i) (x * extEntries M k) =
      extForget (extRowDual R i) (extCoDual R i) x * extEntries M k := by
  have h : extAway [i] k := by
    intro j hj
    rw [List.mem_singleton.mp hj]
    exact hk
  obtain ⟨ha, hb⟩ := extAway_cuts M h i List.mem_cons_self
  rw [extForget, LinearMap.comp_apply, extCut_mul_absent _ _ _ ha,
    extCut_mul_absent _ _ _ hb, LinearMap.comp_apply]

end GraphMatroidUltimate
