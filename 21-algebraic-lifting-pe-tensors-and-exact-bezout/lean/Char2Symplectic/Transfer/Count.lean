import Char2Symplectic.Transfer.Peel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Directed
open Matrix Finset Universal.Frequency
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]
namespace Model
open MvPolynomial
variable (A : Model ι K) (I : Finset ι)

def valid (t : ι → K) := I.card = (A.H t).rank ∧
  ((A.H t).submatrix (Subtype.val : ↥I → ι) (Subtype.val : ↥I → ι)).det ≠ 0

def code (t : ι → K) (j : ι) := if j ∈ I then 0 else A.e j * t j

def cost (k : ℕ) := (1+2*k+1)^k

theorem choices {S : Type} [Fintype S] (g : S → ι → K)
    (hg : Function.Injective (A.code I ∘ g)) (hv : ∀ s, A.valid I (g s))
    (he : ∀ s t, ∀ i ∈ I, g s i = g t i) : Fintype.card S ≤ cost (Fintype.card ι) := by
  cases isEmpty_or_nonempty S with
  | inl => simp
  | inr h =>
    obtain ⟨s⟩ := h
    let e := (Subtype.val : ↥I → ι)
    let U := (A.H (g s)).submatrix e e
    let U' := (C : K →+* MvPolynomial ι K).mapMatrix U
    let b := fun (j : ι) (i : ↥I) => if j ∈ I ∨ A.e j = 0 then 0 else
      C (g s i * A.W i j) + X j * C ((A.e j)⁻¹ * A.W j i)
    have hu (x : ι → K) : (eval x).mapMatrix U' = U := by ext; simp [U']
    have hi (v : S) : U = (A.H (g v)).submatrix e e := by
      ext i j
      by_cases h' : i.val = j.val
      · simp only [U,submatrix_apply,e,h',A.hd,he s v j j.property]
      simp [U,e,H,h',he s v i i.property,he s v j j.property]
    have hdeg (j : ι) (i : ↥I) : (b j i).totalDegree ≤ 1 := by
      unfold b
      split
      · simp
      apply (totalDegree_add _ _).trans
      exact max_le (by rw [totalDegree_C]; decide) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]))
    have hx (v : S) (j : ι) :
        eval (A.code I (g v)) (Chart.equations U' b (fun i => U i i) j) = 0 := by
      rw [Chart.evalEquations,hu]
      by_cases h' : j ∈ I ∨ A.e j = 0
      · have hz : eval (A.code I (g v)) ∘ b j = 0 := by ext; simp [b,h']
        rw [hz,map_zero]
        rcases h' with h'|h' <;> simp [code,h']
      push Not at h'
      have hb : eval (A.code I (g v)) ∘ b j = fun i => A.H (g v) (e i) j := by
        funext i
        have hn : i.val ≠ j := fun h'' => h'.1 (h'' ▸ i.property)
        simp [b,h'.1,h'.2,code,e,H,hn,he s v i i.property]
        have hn' := h'.2
        field_simp
      rw [hb,hi v,code,ite_eq_right_iff.mpr (fun h'' => (h'.1 h'').elim), ← A.hd]
      exact Chart.cramerRelation _ e (A.sym _) (hv v).2
        (by rw [Fintype.card_coe, (hv v).1]) j
    apply smoothFamilyBound (Chart.equations U' b (fun i => U i i)) _ _
      (A.code I ∘ g) hg hx
    · intro v
      apply Chart.jacobian
      rw [hu]
      exact (hv s).2
    · intro j
      refine (Chart.equationsDegree _ _ _ (by intro i l; simp [U']) hdeg j).trans ?_
      rw [Fintype.card_coe]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ I.card_le_univ) _

variable [Fintype K]

def sizeBound (n q : ℕ) := 2^n * (cost n * q^(2*n))

theorem last (T : Finset (ι → K)) (h : A.run ∅ T) (f : Vec ι K →+ K) :
    ∑ t ∈ T, |A.total ∅ f t| ≤ (sizeBound (Fintype.card ι) (Fintype.card K) : ℤ) := by
  let n := Fintype.card ι
  let q := Fintype.card K
  choose p hp hd he using fun t : ↥T => A.extendBasis T h t t.property
  have hI (J : Finset ι) :
      ∑ t ∈ univ.filter (fun t : ↥T => p t = J), |A.total ∅ f t| ≤ (cost n * q^(2*n) : ℤ) := by
    let L := univ.filter (fun t : ↥T => p t = J)
    let g := fun s : ↥L => s.val.val
    have hJ (s : ↥L) : p s.val = J := (mem_filter.mp s.property).2
    have hv (s : ↥L) : A.valid J (g s) := by
      rw [← hJ s]
      exact ⟨hp _,hd _⟩
    let r := fun (s : ↥L) (i : ↥J) => g s i
    have hcard : Fintype.card ↥L ≤ q^J.card * cost n := by
      rw [show q^J.card = Fintype.card (↥J → K) by simp [q]]
      apply countByFibers r
      intro y
      let Z := {s // r s = y}
      have eq (a b : Z) (i : ι) (hi : i ∈ J) : g a.val i = g b.val i :=
        congrFun (a.property.trans b.property.symm) ⟨i,hi⟩
      refine A.choices J (fun s : Z => g s.val) ?_ (fun s => hv s.val) eq
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      refine he a.val.val _ b.val.val.property ?_ ?_
      · intro i hi
        change g a.val i = g b.val i
        by_cases hj : i ∈ J
        · exact eq a b i hj
        have hh := congrFun hab i
        simp only [Function.comp_apply,code,hj,↓reduceIte] at hh
        exact mul_left_cancel₀ hi hh
      · rw [hJ]
        exact eq a b
    have hh : ∑ t ∈ L, |A.total ∅ f t| ≤ ∑ _t ∈ L, (q : ℤ)^(2*n-J.card) := by
      apply sum_le_sum
      intro t ht
      have hr := (hv ⟨t,ht⟩).1
      rw [hr]
      exact A.finalBound f t
    refine hh.trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hle : L.card ≤ q^J.card * cost n := by simpa using hcard
    have hj : J.card ≤ 2*n := by have : J.card ≤ n := J.card_le_univ; omega
    norm_cast
    refine (Nat.mul_le_mul_right _ hle).trans ?_
    rw [Nat.mul_comm _ (cost n), Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  have hsum := sum_le_sum (s := univ) (fun J _ => hI J)
  rw [sum_fiberwise_of_maps_to (fun t _ => mem_univ (p t)), sum_const,card_univ,
    Fintype.card_finset,nsmul_eq_mul] at hsum
  rw [← Finset.sum_attach T (fun t => |A.total ∅ f t|)]
  simpa [sizeBound,n,q] using hsum

end Model
end Char2Symplectic.Directed
