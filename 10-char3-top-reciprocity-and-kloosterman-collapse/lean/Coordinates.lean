import Poisson

open Polynomial Finset
noncomputable section
namespace Top3
local notation "R" => Polynomial (ZMod 3)

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] {D : R}

/-- A presentation of the residue ring by a finite product of fields. -/
structure Coordinates (D : R) (F : ι → Type*) [∀ i, Field (F i)] where
  reduce : R →+* (∀ i, F i)
  kernel : ∀ x, reduce x = 0 ↔ D ∣ x
  bij : Function.Bijective (fun x : Box D.natDegree => reduce x.val)

namespace Coordinates
variable (c : Coordinates D F)

theorem unitShift (h : D.eval 0 ≠ 0) (M : ℕ) (i : ι) : c.reduce (X ^ M) i ≠ 0 := by
  let f := (Pi.evalRingHom F i).comp c.reduce
  change f (X ^ M) ≠ 0
  rw [map_pow]
  apply pow_ne_zero
  intro hx
  have hd : f D = 0 := congrFun ((c.kernel D).mpr dvd_rfl) i
  obtain ⟨g,hg⟩ : X ∣ D - Polynomial.C (D.eval 0) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_C, sub_self]
  have he := congrArg f hg
  rw [map_sub, hd, map_mul, hx, zero_mul, zero_sub, neg_eq_zero] at he
  exact (map_ne_zero_iff (f.comp Polynomial.C) (f.comp Polynomial.C).injective).mpr h he

include c in
theorem oddCoordinate (i : ι) : (2 : F i) ≠ 0 := by
  let f := (Pi.evalRingHom F i).comp c.reduce
  have e : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  have h := congrArg f e
  rw [map_ofNat, map_zero] at h
  have ht : (2 : F i) = -1 := by linear_combination h
  rw [ht]
  exact neg_ne_zero.mpr one_ne_zero

def reps : Box D.natDegree ≃ (∀ i, F i) := Equiv.ofBijective _ c.bij

theorem liftSpec (y : ∀ i, F i) : c.reduce (c.reps.symm y).val = y :=
  c.reps.apply_symm_apply y

theorem samePhase {x y : R} (he : c.reduce x = c.reduce y) : psi D x = psi D y := by
  have hd := (c.kernel (x - y)).mp (by rw [map_sub, he, sub_self])
  exact congrArg ZMod.stdAddChar (resCongr hd)

def phase : AddChar (∀ i, F i) ℂ where
  toFun y := psi D (c.reps.symm y).val
  map_zero_eq_one' := by
    rw [← psiZero D]
    exact c.samePhase (by rw [liftSpec, map_zero])
  map_add_eq_mul' x y := by
    rw [← psiAdd]
    exact c.samePhase (by rw [liftSpec, map_add, liftSpec, liftSpec])

theorem phaseReduce (x : R) : c.phase (c.reduce x) = psi D x :=
  c.samePhase (c.liftSpec _)

variable [DecidableEq ι]

def component (i : ι) : AddChar (F i) ℂ where
  toFun x := c.phase (Pi.single i x)
  map_zero_eq_one' := by rw [Pi.single_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by rw [Pi.single_add, AddChar.map_add_eq_mul]

theorem componentNontrivial (hd : D ≠ 0) (i : ι) : c.component i ≠ 1 := by
  let x := c.reps.symm (Pi.single i 1)
  have hx : c.reduce x.val = Pi.single i 1 := c.liftSpec _
  have hn : x.val ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    have he := congrFun hx i
    simp at he
  have hl : ¬x.val.degree < ↑(0 : ℕ) := by rw [← natDegree_lt_iff_degree_lt hn]; omega
  intro he
  apply separates hd (mem_degreeLT.mp x.property) hl
  ext h
  change psi D (h.val * x.val) = (1 : ℂ)
  rw [← c.phaseReduce, map_mul, hx]
  have hm : c.reduce h.val * Pi.single i 1 = Pi.single i (c.reduce h.val i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hm]
  exact DFunLike.congr_fun he _

/-- For a prime factor p and cofactor E, E*b is the CRT idempotent.
This exhibits the inverse-cofactor twist inside the local character. -/
theorem componentTwist (i : ι) {p E b : R} (hp : p ≠ 0) (he : E ≠ 0)
    (hd : D = E * p) (hi : c.reduce (E * b) = Pi.single i 1) (f : R) :
    c.component i (c.reduce f i) = psi p (b * f) := by
  have hm : c.reduce (E * b * f) = Pi.single i (c.reduce f i) := by
    rw [map_mul, hi]
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  change c.phase (Pi.single i (c.reduce f i)) = _
  rw [← hm, phaseReduce, mul_assoc, psi, psi, hd, resScale he hp]

theorem splitPhase [Fintype ι] (x : R) :
    psi D x = ∏ i, c.component i (c.reduce x i) := by
  have aux (s : Finset ι) :
      c.phase (∑ i ∈ s, Pi.single i (c.reduce x i)) = ∏ i ∈ s, c.component i (c.reduce x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
      rfl
  rw [← aux, univ_sum_single, phaseReduce]

end Coordinates
end Top3
