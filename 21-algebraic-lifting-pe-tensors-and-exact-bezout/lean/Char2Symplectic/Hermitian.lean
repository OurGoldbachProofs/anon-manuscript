import Char2Symplectic.OddSymmetric
import Char2Symplectic.QuadraticField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Curve.Unitary
open Matrix Polynomial Quadratic
variable {F K : Type} [Field F] [DecidableEq F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

abbrev Mat (F K : Type) := Matrix (Option F) (Option F) K

def direction (F K : Type) [DecidableEq F] [Field K] : Mat F K :=
  diagonal (fun i => if i = none then 0 else 1)

def herm (A : Mat F K) := ∀ i j, conj F K (A i j) = A j i

def arrow (d u : F → K) (b : K) : Mat F K :=
  Matrix.of fun i j => match i,j with
  | none, none => b
  | some x, none => u x
  | none, some y => conj F K (u y)
  | some x, some y => if x = y then d x else 0

theorem sym (h : Fintype.card K = Fintype.card F ^ 2) (d u : F → K) (b : K)
    (hd : ∀ i, conj F K (d i) = d i) (hb : conj F K b = b) : herm (arrow d u b) := by
  rintro (_|i) (_|j)
  · exact hb
  · exact twice h _
  · rfl
  by_cases he : i = j
  · subst j; simp [arrow,hd]
  simp [arrow,he,Ne.symm he]

theorem top (d u : F → K) (b : K) (v : Option F → K) (l : F) :
    (arrow d u b *ᵥ v) (some l) = u l * v none + d l * v (some l) := by
  simp [arrow,Matrix.mulVec,dotProduct,Fintype.sum_option,ite_mul]

theorem bottom (d u : F → K) (b : K) (v : Option F → K) :
    (arrow d u b *ᵥ v) none = b * v none + ∑ l, conj F K (u l) * v (some l) := by
  simp [arrow,Matrix.mulVec,dotProduct,Fintype.sum_option]

omit [Field F] [Fintype K] [Algebra F K] in
theorem grid (A : Mat F K) (t : K) (v : Option F → K) (hv : v ≠ 0)
    (hb : (A *ᵥ v) none = 0) (ht : ∀ l, (A *ᵥ v) (some l) + t * v (some l) = 0) :
    (A + t • direction F K).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  rw [add_mulVec,smul_mulVec]
  funext l
  cases l with
  | none => simp [direction,hb,mulVec_diagonal]
  | some l => simpa [direction,mulVec_diagonal] using ht l

variable {T : Mat F K[X]} {n : ℕ} {U : Mat F K[X]}

theorem diagTest (hn : 0 < n) (hU : T = (X : K[X])^n • U) (he : term T n = atPoint U 0)
    (h : UniversalTest (algebraMap F K) (direction F K) herm T) (i : Option F) :
    term T n i i = 0 := by
  cases i with
  | none =>
    let d := fun l : Option F => if l = none then (0 : K) else 1
    apply diagonalFirst hn hU he none d (by intro k hk; simp [d,hk]) (by simp [d])
    apply h
    · intro i j
      by_cases h : i = j
      · subst j; simp [d,apply_ite (conj F K)]
      simp [h,Ne.symm h]
    intro a
    apply grid _ _ (Pi.single none 1) (by simp) (by simp [d])
    intro l; simp
  | some i =>
    let d : Option F → K := fun l => (l.map (fun x => algebraMap F K (x-i))).getD 1
    apply diagonalFirst hn hU he (some i) d _ (by simp [d])
    · apply h
      · intro j k
        by_cases he : j = k
        · subst k; cases j <;> simp [d,fixed]
        simp [he,Ne.symm he]
      intro a
      apply grid _ _ (Pi.single (some (i-a)) 1) (by simp) (by simp)
      intro l
      by_cases h : l = i-a
      · subst l; simp [d]
      simp [h]
    intro j hj
    cases j with
    | none => simp [d]
    | some j =>
      have hji : j ≠ i := fun e => hj (by rw [e])
      exact (map_ne_zero (algebraMap F K)).mpr (sub_ne_zero.mpr hji)

theorem radial (hq : Fintype.card K = Fintype.card F ^ 2)
    (hn : 0 < n) (hU : T = (X : K[X])^n • U) (he : term T n = atPoint U 0)
    (h : UniversalTest (algebraMap F K) (direction F K) herm T) (i : F) :
    term T n none (some i) = 0 ∧ term T n (some i) none = 0 := by
  have hd := diagTest hn hU he h
  apply Quadratic.separate hq
  intro c hc
  let d : F → K := fun l => if l = i then -1 else algebraMap F K (l-i)
  let u : F → K := fun l => if l = i then c else 0
  let A := arrow d u 1
  have bot (v) : (A *ᵥ v) none = v none + conj F K c * v (some i) := by
    rw [bottom]
    simp [u,apply_ite (conj F K),ite_mul]
  have ri (v) : (A *ᵥ v) (some i) = c * v none - v (some i) := by
    rw [top]; simp [d,u,sub_eq_add_neg]
  have rl (v) (l) (hl : l ≠ i) : (A *ᵥ v) (some l) = algebraMap F K (l-i) * v (some l) := by
    rw [top]; simp [u,d,hl]
  have hf : fails T A := by
    apply h A (sym hq d u _ (by intro l; simp [d,apply_ite (conj F K),fixed]) (map_one _))
    intro a
    by_cases ha : a = 0
    · subst a
      let v : Option F → K := Pi.single (some i) 1 - Pi.single none (conj F K c)
      apply grid A _ v (fun hv => by simpa [v] using congrFun hv (some i))
      · rw [bot]; simp [v]
      intro l
      by_cases hl : l = i
      · subst l; rw [ri]; simp [v,hc]
      rw [rl _ _ hl]; simp [v,hl]
    have hl : i-a ≠ i := by simpa using ha
    apply grid A _ (Pi.single (some (i-a)) 1) (by simp) (by rw [bot]; simp [Ne.symm hl])
    intro l
    by_cases hli : l = i
    · subst l; rw [ri]; simp [Ne.symm hl]
    rw [rl _ _ hli]
    by_cases hla : l = i-a
    · subst l; simp
    simp [hla]
  obtain ⟨v,w,hv,hv0,hv1⟩ := obstruction hn hU he hf
  have h0 := congrFun hv0 none
  rw [bot,Pi.zero_apply] at h0
  have hz : v none = -(conj F K c * v (some i)) := eq_neg_of_add_eq_zero_left h0
  have hs (l) (_ : l ≠ none) (hl : l ≠ some i) : v l = 0 := by
    cases l with
    | none => contradiction
    | some l =>
      have hli : l ≠ i := fun e => hl (by rw [e])
      have H := congrFun hv0 (some l)
      rw [rl _ _ hli,Pi.zero_apply] at H
      exact (mul_eq_zero.mp H).resolve_left ((map_ne_zero (algebraMap F K)).mpr (sub_ne_zero.mpr hli))
  have hvi : v (some i) ≠ 0 := by
    intro hi
    apply hv
    funext l
    by_cases h : l = none
    · subst l; simp [hz,hi]
    by_cases h' : l = some i
    · subst l; exact hi
    exact hs l h h'
  have e1 := congrFun hv1 none
  have e2 := congrFun hv1 (some i)
  rw [Pi.add_apply,bot,supportedTwo _ _ (by simp) hs,hd,zero_mul,zero_add,Pi.zero_apply] at e1
  rw [Pi.add_apply,ri,supportedTwo _ _ (by simp) hs,hd,zero_mul,add_zero,hz,Pi.zero_apply] at e2
  apply mul_right_cancel₀ hvi
  rw [zero_mul]
  linear_combination c * e1 - e2 - w (some i) * hc

end Char2Symplectic.Curve.Unitary
