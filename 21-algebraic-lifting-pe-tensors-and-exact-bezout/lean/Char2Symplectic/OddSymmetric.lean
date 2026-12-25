import Char2Symplectic.SymmetricExtra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Curve
open Matrix Polynomial
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem supportedTwo (M : Matrix ι ι K) (v : ι → K) {i j : ι} (h : i ≠ j)
    (hv : ∀ l, l ≠ i → l ≠ j → v l = 0) (k : ι) :
    (M *ᵥ v) k = M k i * v i + M k j * v j := by
  change ∑ l, M k l * v l = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  congr 1
  apply Finset.sum_eq_single i
  · intro l hl hi
    rw [hv l hi (Finset.mem_erase.mp hl).1,mul_zero]
  simp [h]

variable [Fintype K] [DecidableEq K]

theorem symmetricOdd (h2 : (2 : K) ≠ 0) (T : Matrix K K K[X])
    (ht : Tᵀ = T) (h0 : atPoint T 0 = 0) (h1 : atPoint T 1 = 1) :
    ¬ UniversalTest (RingHom.id K) 1 (fun M => Mᵀ = M) T := by
  intro h
  obtain ⟨n,U,hn,hU,he,hne⟩ := firstTerm (nonconstant one_ne_zero h1) h0
  let E := term T n
  have hd (i : K) : E i i = 0 :=
    diagonalFirst hn hU he i (fun l => l-i) (fun _ hl => sub_ne_zero.mpr hl) (sub_self _)
      (diagonalFailure h _ (fun a => ⟨a+i,add_sub_cancel_right _ _⟩))
  apply hne
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j; exact hd i
  let c := (j-i)/2
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hij)) h2
  have hc' : c+c = j-i := by rw [← two_mul]; exact mul_div_cancel₀ _ h2
  let u : K → K := Pi.single i 1 + Pi.single j 1
  let a : K → K := fun l => if l = j then 0 else l-i
  let A := diagonal a + c • vecMulVec u u
  have ha : Aᵀ = A := by
    rw [show A = _ + _ from rfl,transpose_add,diagonal_transpose,transpose_smul]
    congr 2; ext; exact mul_comm _ _
  have row (v : K → K) (l : K) : (A *ᵥ v) l =
      a l * v l + c * ((v i + v j) * u l) := by
    rw [show A = _ + _ from rfl,add_mulVec,smul_mulVec,Pi.add_apply,mulVec_diagonal,
      vecMulVec_mulVec]
    simp [u,add_dotProduct,mul_comm,mul_add,add_mul]
  have ri (v) : (A *ᵥ v) i = c * (v i + v j) := by simp [row,u,a,hij]
  have rj (v) : (A *ᵥ v) j = c * (v i + v j) := by simp [row,u,a,Ne.symm hij]
  have rk (v) (l) (hli : l ≠ i) (hlj : l ≠ j) : (A *ᵥ v) l = (l-i) * v l := by
    simp [row,u,a,hli,hlj]
  have hf : fails T A := by
    apply h A ha
    intro t
    apply exists_mulVec_eq_zero_iff.mp
    suffices ∃ v : K → K, v ≠ 0 ∧ ∀ l, (A *ᵥ v) l + t * v l = 0 by
      obtain ⟨v,hv,hs⟩ := this
      exact ⟨v,hv,by rw [add_mulVec,smul_mulVec,one_mulVec]; exact funext hs⟩
    by_cases ht : t = 0
    · subst t
      refine ⟨Pi.single i 1 - Pi.single j 1, fun he => ?_, fun l => ?_⟩
      · simpa [hij] using congrFun he i
      rw [row]
      by_cases hl : l = i
      · subst l; simp [hij,Ne.symm hij,a]
      by_cases hl' : l = j
      · subst l; simp [hij,Ne.symm hij,a]
      simp [hl,hl',hij,Ne.symm hij]
    by_cases h' : i-t = j
    · have ht' : c+c+t = 0 := by rw [hc',← h']; ring
      refine ⟨u,fun he => ?_,fun l => ?_⟩
      · simpa [u,hij] using congrFun he i
      by_cases hl : l = i
      · subst l; rw [ri]; simpa [u,hij,Ne.symm hij,mul_add] using ht'
      by_cases hl' : l = j
      · subst l; rw [rj]; simpa [u,hij,Ne.symm hij,mul_add] using ht'
      rw [rk _ _ hl hl']; simp [u,hl,hl']
    have hi : i-t ≠ i := by simpa using ht
    refine ⟨Pi.single (i-t) 1,by simp,fun l => ?_⟩
    rw [row]
    by_cases hl : l = i-t
    · subst l; simp [a,h',Ne.symm hi,Ne.symm h']
    simp [hl,Ne.symm hi,Ne.symm h']
  obtain ⟨v,w,hv,hv0,hv1⟩ := obstruction hn hU he hf
  have hs (l) (hi : l ≠ i) (hj : l ≠ j) : v l = 0 := by
    have H := congrFun hv0 l
    rw [rk _ _ hi hj,Pi.zero_apply] at H
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hi)
  have hij' := congrFun hv0 i
  rw [ri,Pi.zero_apply] at hij'
  have hj := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hij').resolve_left hc)
  have hvj : v j ≠ 0 := by
    intro hz
    apply hv
    funext l
    by_cases hl : l = i
    · subst l; simp [hj,hz]
    by_cases hl' : l = j
    · subst l; exact hz
    exact hs l hl hl'
  have hsym : E j i = E i j := congrArg (fun M => (M i j).coeff n) ht
  have hI := congrFun hv1 i
  have hJ := congrFun hv1 j
  change (A *ᵥ w) i + (E *ᵥ v) i = 0 at hI
  change (A *ᵥ w) j + (E *ᵥ v) j = 0 at hJ
  rw [ri,supportedTwo _ _ hij hs,hd] at hI
  rw [rj,supportedTwo _ _ hij hs,hd,hsym,hj] at hJ
  change E i j = 0
  apply (mul_eq_zero.mp (show E i j * v j = 0 from ?_)).resolve_right hvj
  apply (mul_eq_zero.mp (show (2 : K) * (E i j * v j) = 0 from ?_)).resolve_left h2
  linear_combination hI - hJ

end Char2Symplectic.Curve
