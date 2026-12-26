import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
Contractions in the exterior algebra. A sweep removes coordinates in the given list order.
The sign in the grouped formula comes from bringing two sweeps into paired order.
-/

noncomputable section

namespace GraphMatroidUltimate

open ExteriorAlgebra

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Left interior multiplication by a dual vector. -/
abbrev extCut (d : Module.Dual R V) : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V :=
  CliffordAlgebra.contractLeft d

theorem extCut_gen (d : Module.Dual R V) (v : V) (x : ExteriorAlgebra R V) :
    extCut d (ι R v * x) = d v • x - ι R v * extCut d x :=
  CliffordAlgebra.contractLeft_ι_mul d v x

/-- Contract successively, beginning with the head. -/
def extSweep (a : I → Module.Dual R V) :
    List I → ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V
  | [] => LinearMap.id
  | i :: l => (extSweep a l).comp (extCut (a i))

theorem extSweep_cons (a : I → Module.Dual R V) (i : I) (l : List I) (x : ExteriorAlgebra R V) :
    extSweep a (i :: l) x = extSweep a l (extCut (a i) x) := by
  rw [extSweep, LinearMap.comp_apply]

theorem extSweep_cross (a : I → Module.Dual R V) (l : List I)
    (v : V) (hv : ∀ i ∈ l, a i v = 0) (x : ExteriorAlgebra R V) :
    extSweep a l (ι R v * x) = ((-1 : R) ^ l.length) • (ι R v * extSweep a l x) := by
  induction l generalizing x with
  | nil => simp [extSweep]
  | cons i l ih =>
    rw [extSweep_cons, extCut_gen, hv i List.mem_cons_self, zero_smul, zero_sub, map_neg,
      ih (fun j hj => hv j (List.mem_cons_of_mem _ hj)), extSweep_cons, List.length_cons,
      pow_succ', mul_smul, neg_one_smul]

theorem extSweep_slide (a : I → Module.Dual R V) (l : List I)
    (d : Module.Dual R V) (x : ExteriorAlgebra R V) :
    extSweep a l (extCut d x) = ((-1 : R) ^ l.length) • extCut d (extSweep a l x) := by
  induction l generalizing x with
  | nil => simp [extSweep]
  | cons i l ih =>
    rw [extSweep_cons, CliffordAlgebra.contractLeft_comm, map_neg, ih, extSweep_cons,
      List.length_cons, pow_succ', mul_smul, neg_one_smul]

/-- Two adjacent contractions, used to forget one switch. -/
def extForget (a b : Module.Dual R V) : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V :=
  (extCut b).comp (extCut a)

theorem extForget_comm (a b c d : Module.Dual R V) (x : ExteriorAlgebra R V) :
    extForget a b (extForget c d x) = extForget c d (extForget a b x) := by
  simp only [extForget, LinearMap.comp_apply, extCut]
  rw [CliffordAlgebra.contractLeft_comm a d, CliffordAlgebra.contractLeft_comm a c,
    map_neg, map_neg, map_neg, neg_neg, CliffordAlgebra.contractLeft_comm b d,
    CliffordAlgebra.contractLeft_comm b c, map_neg, neg_neg]

/-- A sweep of switches, one pair of coordinates at a time. -/
def extPaired (a b : I → Module.Dual R V) :
    List I → ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V
  | [] => LinearMap.id
  | i :: l => (extPaired a b l).comp (extForget (a i) (b i))

theorem extPaired_perm (a b : I → Module.Dual R V) {l m : List I} (h : l.Perm m) :
    extPaired a b l = extPaired a b m := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [extPaired, extPaired, ih]
  | swap i j l =>
    apply LinearMap.ext
    intro x
    simp only [extPaired, LinearMap.comp_apply]
    rw [extForget_comm]
  | trans _ _ h k => exact h.trans k

theorem extPaired_group (a b : I → Module.Dual R V) (l : List I) (x : ExteriorAlgebra R V) :
    extPaired a b l x =
      ((-1 : R) ^ l.length.choose 2) • extSweep b l (extSweep a l x) := by
  induction l generalizing x with
  | nil => simp [extPaired, extSweep]
  | cons i l ih =>
    rw [extPaired, LinearMap.comp_apply, ih, extForget, LinearMap.comp_apply, extSweep_slide,
      map_smul, smul_smul, ← pow_add, extSweep_cons, extSweep_cons, List.length_cons,
      Nat.choose_succ_succ _ 1, Nat.choose_one_right, add_comm]

theorem extCut_absent (a : I → Module.Dual R V) (v : I → V)
    (i : I) (l : List I) (h : ∀ j ∈ l, a i (v j) = 0) :
    extCut (a i) (l.map fun j => ι R (v j)).prod = 0 := by
  induction l with
  | nil => exact CliffordAlgebra.contractLeft_one _ _
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, extCut_gen, h j List.mem_cons_self, zero_smul,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), mul_zero, sub_zero]

/-- Calibration on an ordered list of distinct generators dual to the cuts. -/
theorem extSweep_standard (a : I → Module.Dual R V) (v : I → V)
    (h : ∀ i, a i (v i) = 1) (h' : ∀ i j, i ≠ j → a i (v j) = 0)
    (l : List I) (hl : l.Nodup) :
    extSweep a l (l.map fun i => ι R (v i)).prod = 1 := by
  induction l with
  | nil => simp [extSweep]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, extSweep_cons, extCut_gen, h, one_smul,
      extCut_absent a v i l (fun j hj => h' i j (fun e => hi (e ▸ hj))),
      mul_zero, sub_zero, ih hl]

end GraphMatroidUltimate
