import Char2Symplectic.Hermitian
import Char2Symplectic.Alternating
import Char2Symplectic.BinaryTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Curve.Unitary
open Matrix Polynomial Quadratic
variable {F K : Type} [Field F] [DecidableEq F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
variable {T : Mat F K[X]} {n : ℕ} {U : Mat F K[X]}

theorem isotropicPair (hq : Fintype.card K = Fintype.card F ^ 2)
    (hn : 0 < n) (hU : T = (X : K[X])^n • U) (he : term T n = atPoint U 0)
    (h : UniversalTest (algebraMap F K) (direction F K) herm T) (i j : F) (hij : i ≠ j) :
    term T n (some j) (some i) = 0 ∧ term T n (some i) (some j) = 0 := by
  have hd := diagTest hn hU he h
  apply Quadratic.separate hq
  intro c hc
  let d : F → K := fun l => if l = i then 0 else if l = j then 0 else 1
  let u : F → K := fun l => if l = i then 1 else if l = j then conj F K c else 0
  let A := arrow d u 0
  have bot (v) : (A *ᵥ v) none = v (some i) + c * v (some j) := by
    rw [bottom,zero_mul,zero_add,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h' : ∑ l ∈ Finset.univ.erase i, conj F K (u l) * v (some l) = c * v (some j) := by
      rw [Finset.sum_eq_single j]
      · simp [u,Ne.symm hij,twice hq]
      · intro l hli hlj
        simp [u,(Finset.mem_erase.mp hli).1,hlj]
      simp [Ne.symm hij]
    rw [h']
    simp [u]
  have ri (v) : (A *ᵥ v) (some i) = v none := by rw [top]; simp [d,u]
  have rj (v) : (A *ᵥ v) (some j) = conj F K c * v none := by
    rw [top]; simp [d,u,Ne.symm hij]
  have rl (v) (l) (hi : l ≠ i) (hj : l ≠ j) : (A *ᵥ v) (some l) = v (some l) := by
    rw [top]; simp [u,d,hi,hj]
  have hf : fails T A := by
    apply h A (sym hq d u _ (by intro l; simp [d,apply_ite (conj F K)]) (map_zero _))
    intro a
    let v : Option F → K := fun l => match l with
      | none => algebraMap F K a * c
      | some k => if k = i then -c else if k = j then 1 else 0
    apply grid A _ v (fun hv => by simpa [v,Ne.symm hij] using congrFun hv (some j))
    · rw [bot]; simp [v,Ne.symm hij]
    intro l
    by_cases hi : l = i
    · subst l; rw [ri]; simp [v]
    by_cases hj : l = j
    · subst l; rw [rj]
      simp [v,Ne.symm hij]
      linear_combination algebraMap F K a * hc
    rw [rl _ _ hi hj]; simp [v,hi,hj]
  obtain ⟨v,w,hv,hv0,hv1⟩ := obstruction hn hU he hf
  have h0 := congrFun hv0 none
  rw [bot,Pi.zero_apply] at h0
  have hz : v (some i) = -(c * v (some j)) := eq_neg_of_add_eq_zero_left h0
  have hs (l) (hi : l ≠ some i) (hj : l ≠ some j) : v l = 0 := by
    cases l with
    | none => exact (ri v).symm.trans (congrFun hv0 _)
    | some l => exact (rl v l (fun e => hi (by rw [e])) (fun e => hj (by rw [e]))).symm.trans (congrFun hv0 _)
  have hvj : v (some j) ≠ 0 := by
    intro hj
    apply hv
    funext l
    by_cases h : l = some i
    · subst l; simp [hz,hj]
    by_cases h' : l = some j
    · subst l; exact hj
    exact hs l h h'
  have e1 := congrFun hv1 (some i)
  have e2 := congrFun hv1 (some j)
  have h' : some i ≠ some j := by simp [hij]
  rw [Pi.add_apply,ri,supportedTwo _ _ h' hs,hd,zero_mul,zero_add,Pi.zero_apply] at e1
  rw [Pi.add_apply,rj,supportedTwo _ _ h' hs,hd,zero_mul,add_zero,hz,Pi.zero_apply] at e2
  apply mul_right_cancel₀ hvj
  rw [zero_mul]
  linear_combination conj F K c * e1 - e2

/-- Even a curve with unrestricted entries cannot pass these Hermitian tests. -/
theorem hermitian (hq : Fintype.card K = Fintype.card F ^ 2)
    (T : Mat F K[X]) (h0 : atPoint T 0 = 0) (h1 : atPoint T 1 = direction F K) :
    ¬ UniversalTest (algebraMap F K) (direction F K) herm T := by
  have hb : direction F K ≠ 0 := by
    intro he
    have hx := congrArg (fun M => M (some 0) (some 0)) he
    simp [direction] at hx
  intro h
  obtain ⟨n,U,hn,hU,he,hne⟩ := firstTerm (nonconstant hb h1) h0
  apply hne
  apply Matrix.ext
  rintro (_|i) (_|j)
  · exact diagTest hn hU he h none
  · exact (radial hq hn hU he h j).1
  · exact (radial hq hn hU he h i).2
  by_cases hij : i = j
  · subst j; exact diagTest hn hU he h (some i)
  exact (isotropicPair hq hn hU he h i j hij).2

end Char2Symplectic.Curve.Unitary
