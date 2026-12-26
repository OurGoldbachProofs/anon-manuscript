import TwistCompatibility.Elliptic.Boundary.Eq9Counting

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.Chain
open TwistCompatibility.Upstream.Graph (Data quadric row pair)
abbrev VectorTwo (K : Type) := Fin 2 → K
open Matrix hiding row

variable (K : Type) [Field K]

def flip : VectorTwo K ≃ₗ[K] VectorTwo K := LinearEquiv.ofInvolutive
  ({ toFun := fun x => ![x 1,x 0]
     map_add' := by intros; ext i; fin_cases i <;> rfl
     map_smul' := by intros; ext i; fin_cases i <;> rfl } : VectorTwo K →ₗ[K] VectorTwo K)
  (by intro v; ext i; fin_cases i <;> rfl)

def changeAt (n : ℕ) : VectorTwo K ≃ₗ[K] VectorTwo K :=
  if n % 2 = 0 then LinearEquiv.refl _ _ else flip K

def ports : Ports K 0 := ⟨0,0,0,0⟩

section
variable [CharP K 2]

/-- All rows are upper. The strict lower triangle computes the running total. -/
def data (m : ℕ) : Data K (m+1) where
  e := fun _ => 1
  s := 0
  W := Matrix.of fun i j => if j.val < i.val then 1 else 0
  C i := changeAt K i.val
  line := 0
  symp i a b := by
    unfold changeAt
    split
    · rfl
    change pair ![a 1,a 0] ![b 1,b 0] = pair a b
    simp [pair,add_comm]
  reciprocity i j := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.not_gt,h.ne]
    · obtain rfl := h
      simp [CharTwo.add_self_eq_zero]
    simp [h,h.not_gt,h.ne']

theorem normal (m : ℕ) : Ports.Normal (data K m) := by simp [Ports.Normal,data]

theorem rank_one (m : ℕ) : (tests (data K m) 0 Finset.univ).rank = 1 := by
  let M := tests (data K m) 0 Finset.univ
  have hs : Set.range M.row = {0,M.row 0} := by
    have h : M.row 1 = 0 := rfl
    ext x
    simp only [Set.mem_range,Fin.exists_fin_two,Set.mem_insert_iff,Set.mem_singleton_iff,h,eq_comm]
    exact or_comm
  have hn : M.row 0 ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0,Finset.mem_univ _⟩ : (1:K) = 0)
  change M.rank = _
  rw [rank_eq_finrank_span_row,hs,Submodule.span_insert_zero,finrank_span_singleton hn]

variable {K} {m : ℕ}

def cone (n : ℕ) (x : VectorTwo K) := (x 0 + x 1) * (if n%2 = 0 then x 0 else x 1)

theorem step (i : ℕ) (x y : VectorTwo K) :
    quadric 0 1 (changeAt K i y) (changeAt K i x) =
      cone (i+1) (x+y) + cone i x := by
  have h (a b c d : K) :
      c*b+d*a+c*d+(a+b+d)^2 = (a+c+(b+d))*(b+d)+(a+b)*a := by
    linear_combination (a*d) * CharTwo.two_eq_zero (R := K)
  by_cases hi : i%2 = 0
  · have hs : (i+1)%2 ≠ 0 := by omega
    simp only [changeAt,hi,↓reduceIte,LinearEquiv.refl_apply,quadric,pair,
      one_mul,zero_mul,add_zero,cone,hs,Pi.add_apply]
    exact h _ _ _ _
  have hs : (i+1)%2 = 0 := by omega
  simp only [changeAt,hi,↓reduceIte,cone,hs,Pi.add_apply]
  change quadric 0 1 ![y 1,y 0] ![x 1,x 0] = _
  have ht := h (x 1) (x 0) (y 1) (y 0)
  rw [add_comm (x 1+y 1),add_comm (x 1) (x 0)] at ht
  simpa [quadric,pair,add_comm] using ht

end

variable {K} {m : ℕ}

def acc (v : Fin (m+1) → VectorTwo K) (t : ℕ) : VectorTwo K :=
  ∑ i, if i.val < t then v i else 0

theorem start (v : Fin (m+1) → VectorTwo K) : acc v 0 = 0 := by simp [acc]

theorem finish (v : Fin (m+1) → VectorTwo K) : acc v (m+1) = ∑ i, v i := by
  simp only [acc,Fin.isLt,↓reduceIte]

theorem advance (v : Fin (m+1) → VectorTwo K) (i : Fin (m+1)) :
    acc v (i.val+1) = acc v i.val + v i := by
  have h : v i = ∑ j : Fin (m+1), if j = i then v j else 0 := by simp
  rw [acc,acc]
  conv_rhs => rhs; rw [h]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    simp
  have h' : j.val ≠ i.val := fun e => he (Fin.ext e)
  simp [he,show j.val < i.val+1 ↔ j.val < i.val by omega]

variable [CharP K 2]

def good (v : Fin (m+1) → VectorTwo K) := (ports K).Locus (data K m) 0 Finset.univ 0 v

theorem input_eq (v : Fin (m+1) → VectorTwo K) (i : Fin (m+1)) :
    (ports K).input (data K m) 0 0 v i = acc v i.val := by
  simp [Ports.input,ports,data,TwistCompatibility.Upstream.Graph.row,acc,ite_smul]

theorem good_iff (v : Fin (m+1) → VectorTwo K) :
    good v ↔ acc v (m+1) = 0 ∧ ∀ i : Fin (m+1),
      cone (i.val+1) (acc v (i.val+1)) + cone i.val (acc v i.val) = 0 := by
  simp only [good,Ports.Locus,input_eq]
  simp only [Ports.Supported,Ports.output,data,ports,Finset.mem_univ,
    not_true_eq_false,IsEmpty.forall_iff,implies_true,true_and,map_zero,Pi.zero_apply,one_ne_zero,
    and_true,true_implies,step,finish]
  simp [TwistCompatibility.Upstream.Graph.row,advance]

theorem cone_zero (v : Fin (m+1) → VectorTwo K) (hv : good v) :
    ∀ i : ℕ, i ≤ m+1 → cone i (acc v i) = 0 := by
  intro i
  induction i with
  | zero => simp [start,cone]
  | succ i ih =>
    intro hi
    have he := ((good_iff v).mp hv).2 ⟨i,hi⟩
    change cone (i+1) (acc v (i+1)) + cone i (acc v i) = 0 at he
    rwa [ih (by omega),add_zero] at he

end TwistCompatibility.Elliptic.Boundary.EqNine.Chain
