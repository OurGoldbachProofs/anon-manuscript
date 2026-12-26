import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Hamming
open Finset Module
open scoped Classical

/-- The variable a counts nonzero scalars. -/
def layer (a n j : ℕ) : ℕ := n.choose j * a^j

def ball (a n r : ℕ) : ℕ := ∑ j ∈ range (r+1), layer a n j

theorem layer_convolution (a m n r : ℕ) :
    layer a (m+n) r = ∑ j ∈ range (r+1), layer a m j * layer a n (r-j) := by
  unfold layer
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => m.choose i * n.choose j), sum_mul]
  apply sum_congr rfl
  intro j hj
  have hp : a^r = a^j * a^(r-j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [hp]
  ring

theorem ball_convolution (a m n r : ℕ) :
    ball a (m+n) r = ∑ j ∈ range (r+1), layer a m j * ball a n (r-j) := by
  induction r with
  | zero => simp [ball, layer]
  | succ r ih =>
    have step (b i : ℕ) : ball a b (i+1) = ball a b i + layer a b (i+1) :=
      sum_range_succ _ _
    rw [step, ih, layer_convolution, sum_range_succ _ (r+1), sum_range_succ
      (f := fun j => layer a m j * ball a n (r+1-j)), ← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [show r+1-j = r-j+1 by omega, step, mul_add]
    · simp [ball]

/-- Restricting a projection to the column space discards at least the
dimension of any independent space of lifted quotient columns. -/
theorem projection_loss {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [FiniteDimensional K V]
    (P : V →ₗ[K] W) (U L : Submodule K V) (R : Submodule K W)
    (hL : L ≤ U) (hk : L ≤ LinearMap.ker P) (hR : R ≤ U.map P) :
    finrank K L + finrank K R ≤ finrank K U := by
  let f := P.domRestrict U
  let g : L →ₗ[K] LinearMap.ker f :=
    (Submodule.inclusion hL).codRestrict _ fun x => hk x.property
  have gi : Function.Injective g := fun _ _ e =>
    Subtype.ext (congrArg (fun x : LinearMap.ker f => x.val.val) e)
  have hi : R ≤ LinearMap.range f := by
    unfold f
    rw [LinearMap.range_domRestrict]
    exact hR
  rw [add_comm, ← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono hi) (LinearMap.finrank_le_finrank_of_injective gi)

theorem remaining_budget (a m r s : ℕ) :
    (if s ≤ r then ball a m (r-s) else 0) =
      ∑ j ∈ range (r+1), if j+s ≤ r then layer a m j else 0 := by
  rw [← sum_filter]
  split
  · have e : (range (r+1)).filter (fun j => j+s ≤ r) = range (r-s+1) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [e, ball]
  · have e : (range (r+1)).filter (fun j => j+s ≤ r) = ∅ := by
      ext j
      simp only [mem_filter, mem_range, notMem_empty, iff_false]
      omega
    rw [e, sum_empty]

/-- Cumulative bounds on the quotient suffice. Internal ranks may
depend on the quotient point through an arbitrary affine translation. -/
theorem closed_recursion {X Y : Type} [Fintype X] [Fintype Y]
    (a m n r : ℕ) (total inner : Y → X → ℕ) (outer : Y → ℕ)
    (loss : ∀ y x, outer y + inner y x ≤ total y x)
    (fiber : ∀ y, outer y ≤ r →
      #{x | inner y x ≤ r - outer y} ≤ ball a m (r - outer y))
    (quotient : ∀ i ≤ r, #{y | outer y ≤ i} ≤ ball a n i) :
    #{z : Y × X | total z.1 z.2 ≤ r} ≤ ball a (m+n) r := by
  have hy (y : Y) : #{x | total y x ≤ r} ≤
      ∑ j ∈ range (r+1), if j + outer y ≤ r then layer a m j else 0 := by
    rw [← remaining_budget]
    split
    · rename_i hs
      refine le_trans (card_le_card ?_) (fiber y hs)
      intro x hx
      have h := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,by have := loss y x; omega⟩
    · rw [show univ.filter (fun x => total y x ≤ r) = (∅ : Finset X) by
        ext x
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have := loss y x
        omega, card_empty]
  rw [card_filter, Fintype.sum_prod_type, ball_convolution]
  simp_rw [← card_filter]
  refine (sum_le_sum (fun y _ => hy y)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have eq (y : Y) : j + outer y ≤ r ↔ outer y ≤ r-j := by omega
  simp_rw [eq, ← sum_filter, sum_const, smul_eq_mul, mul_comm _ (layer a m j)]
  exact Nat.mul_le_mul_left _ (quotient _ (by omega))

end TensorRigidity.Hamming
