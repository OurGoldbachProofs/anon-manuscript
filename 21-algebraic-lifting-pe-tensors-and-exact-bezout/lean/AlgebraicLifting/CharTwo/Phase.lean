import AlgebraicLifting.CharTwo.FourierTrace
import AlgebraicLifting.CharTwo.Schur

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Fintype ι] [Field K]

abbrev Vec (ι K : Type) := (ι → K) × (ι → K)
abbrev V (K : Type) := Fin 2 → K

structure Model (ι K : Type) [Fintype ι] [Field K] where
  W : Matrix ι ι K
  e : ι → K
  L : Vec ι K →+ (ι → K)
  low : ∀ i, e i = 0 → ∀ z, W i ⬝ᵥ z.1 = 0 → W i ⬝ᵥ z.2 = 0 → L z i = 0

namespace Model
variable (A : Model ι K)

def u (i : ι) (z : Vec ι K) : V K := ![A.W i ⬝ᵥ z.1, A.W i ⬝ᵥ z.2]
def Q (z : Vec ι K) (i : ι) :=
  z.2 i * (A.W i ⬝ᵥ z.1) + z.1 i * (A.W i ⬝ᵥ z.2) + A.e i * z.2 i * z.1 i + A.L z i
theorem uAdd (i : ι) (v w : Vec ι K) : A.u i (v+w) = A.u i v + A.u i w := by
  ext l
  fin_cases l <;> simp [u,dotProduct_add]

def mask (B : Finset ι) (z : Vec ι K) : ℤ := if ∀ i ∈ B, A.u i z ≠ 0 then 1 else 0

theorem lowZero (i : ι) (hi : A.e i = 0) (z : Vec ι K) (hz : A.u i z = 0) :
    A.Q z i = 0 := by
  have hx : A.W i ⬝ᵥ z.1 = 0 := congrFun hz 0
  have hy : A.W i ⬝ᵥ z.2 = 0 := congrFun hz 1
  simp [Q,hx,hy,hi,A.low i hi z hx hy]

variable [DecidableEq ι]

def H (t : ι → K) :=
  diagonal t * A.W + (diagonal t * A.W)ᵀ + diagonal (fun i => A.e i * t i)

theorem sym (t : ι → K) : (A.H t)ᵀ = A.H t := by simp [H,add_comm]

theorem phase (t : ι → K) (z : Vec ι K) :
    t ⬝ᵥ A.Q z = z.2 ⬝ᵥ A.H t *ᵥ z.1 + t ⬝ᵥ A.L z := by
  rw [H,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,dotProduct_transpose_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Q, mulVec, dotProduct]
  ring

theorem hd [CharP K 2] (t : ι → K) (i : ι) : A.H t i i = A.e i * t i := by
  simp [H,mul_comm,CharTwo.add_self_eq_zero]

theorem changePhase (t : ι → K) (v : ι → K) (a b : K) (z : Vec ι K) :
    t ⬝ᵥ A.Q (z + (a • v,b • v)) = t ⬝ᵥ A.Q z + t ⬝ᵥ A.Q (a • v,b • v) +
      a * (v ⬝ᵥ A.H t *ᵥ z.2) + b * (v ⬝ᵥ A.H t *ᵥ z.1) := by
  simp only [phase, Prod.snd_add, Prod.fst_add, map_add, dotProduct_add, add_dotProduct,
    mulVec_add, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have h : z.2 ⬝ᵥ A.H t *ᵥ v = v ⬝ᵥ A.H t *ᵥ z.2 := by
    conv_lhs => rw [← A.sym t, dotProduct_transpose_mulVec]
  rw [h]
  ring

variable [CharP K 2] [Fintype K]

def total (B : Finset ι) (f : Vec ι K →+ K) (t : ι → K) : ℤ :=
  ∑ z, A.mask B z * χ (t ⬝ᵥ A.Q z + f z)

theorem finalBound (f : Vec ι K →+ K) (t : ι → K) :
    |A.total ∅ f t| ≤ (Fintype.card K : ℤ)^(2*Fintype.card ι-(A.H t).rank) := by
  let g := fun z => t ⬝ᵥ A.L z + f z
  have ha (x y : Vec ι K) : g (x+y) = g x + g y := by
    simp only [g,map_add,dotProduct_add]; ring
  have he : A.total ∅ f t = bil (A.H t) (fun x => g (x,0)) (fun y => g (0,y)) := by
    rw [total,Fintype.sum_prod_type,bil]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [mask, notMem_empty, false_implies, implies_true, ↓reduceIte, one_mul,
      phase,add_assoc, ← ha,Prod.mk_add_mk,add_zero,zero_add,g]
  rw [he, ← bil_zero]
  apply bil_bound
  intro x y
  simpa using ha (0,x) (0,y)

def twist (f : Vec ι K →+ K) (j : ι) (a : V K) : Vec ι K →+ K where
  toFun z := f z + a ⬝ᵥ A.u j z
  map_zero' := by simp [u]
  map_add' x y := by rw [map_add,uAdd,dotProduct_add]; ring

theorem expand (B : Finset ι) (j : ι) (hj : j ∈ B) (f : Vec ι K →+ K) (t : ι → K) :
    A.total B f t * (Fintype.card K : ℤ)^2 =
    A.total (B.erase j) f t * (Fintype.card K : ℤ)^2 -
      ∑ a, A.total (B.erase j) (A.twist f j a) t := by
  unfold total
  rw [sum_mul, sum_mul, sum_comm (s := univ) (t := univ) (f := fun (a : V K) z =>
    A.mask (B.erase j) z * χ (t ⬝ᵥ A.Q z + (A.twist f j a) z)), ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have hχ (a : V K) : χ (t ⬝ᵥ A.Q z + A.twist f j a z) =
      χ (t ⬝ᵥ A.Q z + f z) * χ (a ⬝ᵥ A.u j z) := by
    rw [← χ_add, add_assoc]; rfl
  simp_rw [hχ, ← mul_sum, orth, Fintype.card_fin]
  have hm : A.mask B z = if A.u j z = 0 then 0 else A.mask (B.erase j) z := by
    conv_lhs => rw [← insert_erase hj]
    simp only [mask,forall_mem_insert]
    split_ifs <;> tauto
  rw [hm]
  split <;> ring

end Model
end AlgebraicLifting.CharTwo.Directed
