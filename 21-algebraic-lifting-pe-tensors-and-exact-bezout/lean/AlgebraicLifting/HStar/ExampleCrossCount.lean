import AlgebraicLifting.HStar.Stanley

/-! The integer octahedron. In the first coordinate, move the nonnegative
half-line up by one and the negative half-line down by one. The two missing
slices have first coordinate zero and minus one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar

open Ehrhart MixedVolume Finset Polynomial

def crossBall (m : ℕ) : Set (Fin m → ℝ) := {x | ∑ i, |x i| ≤ 1}

namespace Cross

variable {m t : ℕ}

abbrev Points (m t : ℕ) := {z : Fin m → ℤ // ∑ i, |z i| ≤ (t:ℤ)}

instance (m t : ℕ) : Finite (Points m t) := by
  apply (Set.finite_coe_iff (s := {z : Fin m → ℤ | ∑ i, |z i| ≤ (t:ℤ)})).mpr
  apply (Set.finite_Icc (fun _ : Fin m => -(t:ℤ)) (fun _ => (t:ℤ))).subset
  intro z hz
  have h (i) : -(t:ℤ) ≤ z i ∧ z i ≤ t :=
    abs_le.mp ((single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hz)
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

def outward (z : ℤ) := if 0 ≤ z then z+1 else z-1

theorem abs_outward (z : ℤ) : |outward z| = |z| + 1 := by
  unfold outward
  split_ifs with h
  · rw [abs_of_nonneg (by omega : 0 ≤ z+1),abs_of_nonneg h]
  rw [abs_of_neg (by omega : z-1 < 0),abs_of_neg (by omega : z < 0)]
  omega

def split : Points (m+1) t ⊕ Points m (t+1) ⊕ Points m t → Points (m+1) (t+1)
  | .inl z => ⟨Fin.cons (outward (z.val 0)) (Fin.tail z.val),by
      have h := z.property
      rw [Fin.sum_univ_succ] at h ⊢
      simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail,abs_outward]
      omega⟩
  | .inr (.inl z) => ⟨Fin.cons 0 z.val,by
      simpa only [Fin.sum_univ_succ,Fin.cons_zero,abs_zero,zero_add,Fin.cons_succ] using z.property⟩
  | .inr (.inr z) => ⟨Fin.cons (-1) z.val,by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,abs_neg,abs_one]
      have h := z.property
      omega⟩

theorem split_injective : Function.Injective (split (m := m) (t := t)) := by
  rintro (x|x|x) (y|y|y) he <;>
    have h := congrFun (congrArg Subtype.val he) 0 <;>
    simp only [split,Fin.cons_zero,outward] at h
  all_goals try omega
  · congr 1
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => omega
    | succ j => simpa [split,Fin.tail] using congrFun (congrArg Subtype.val he) j.succ
  all_goals
    congr 2
    apply Subtype.ext
    funext j
    simpa [split] using congrFun (congrArg Subtype.val he) j.succ

theorem split_surjective : Function.Surjective (split (m := m) (t := t)) := by
  intro p
  have h := p.property
  rw [Fin.sum_univ_succ] at h
  let y := Fin.tail p.val
  change |p.val 0| + (∑ j, |y j|) ≤ ↑(t+1) at h
  by_cases h0 : p.val 0 = 0
  · refine ⟨.inr (.inl ⟨y,by rw [h0,abs_zero,zero_add] at h; exact h⟩),Subtype.ext ?_⟩
    change Fin.cons (0:ℤ) y = p.val
    rw [← h0,Fin.cons_self_tail]
  by_cases h1 : p.val 0 = -1
  · refine ⟨.inr (.inr ⟨y,by rw [h1,abs_neg,abs_one] at h; omega⟩),Subtype.ext ?_⟩
    change Fin.cons (-1:ℤ) y = p.val
    rw [← h1,Fin.cons_self_tail]
  let a := if 0 < p.val 0 then p.val 0 - 1 else p.val 0 + 1
  have he : outward a = p.val 0 := by unfold outward a; omega
  refine ⟨.inl ⟨Fin.cons a y,?_⟩,Subtype.ext ?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have h' := abs_outward a
    rw [he] at h'
    omega
  simp only [split,Fin.cons_zero,Fin.tail_cons,he]
  exact Fin.cons_self_tail _

theorem zero_mem (m : ℕ) : 0 ∈ crossBall m := by
  simp [crossBall]

open scoped Pointwise in
theorem count_positive (m t : ℕ) (ht : 0 < t) : count (crossBall m) t = Nat.card (Points m t) := by
  have hp : (0:ℝ) < t := by positivity
  have he (z : Fin m → ℤ) : embedZ z ∈ (t : ℝ) • crossBall m ↔ ∑ i, |z i| ≤ (t:ℤ) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne']
    simp only [crossBall,Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr hp),← Finset.mul_sum,inv_mul_le_iff₀ hp,mul_one,embedGrid]
    norm_cast
  simp only [count,he,Points]

theorem count_one_zero (m : ℕ) : Nat.card (Points m 0) = 1 := by
  have he (z : Fin m → ℤ) : (∑ i, |z i| ≤ ((0 : ℕ) : ℤ)) ↔ z = 0 := by
    constructor
    · intro h
      funext j
      have hh := (single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans h
      simpa using hh
    rintro rfl
    simp
  simp only [Points,he]
  simp

theorem count_eq (m t : ℕ) : count (crossBall m) t = Nat.card (Points m t) := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · rw [count_zero (show (crossBall m).Nonempty from ⟨_,zero_mem m⟩),count_one_zero]
  exact count_positive m t ht

theorem count_step (m t : ℕ) :
    count (crossBall (m+1)) (t+1) =
      count (crossBall (m+1)) t + (count (crossBall m) (t+1) + count (crossBall m) t) := by
  simp only [count_eq]
  rw [← Nat.card_eq_of_bijective split ⟨split_injective,split_surjective⟩,Nat.card_sum,Nat.card_sum]

end Cross

end AlgebraicLifting.HStar
