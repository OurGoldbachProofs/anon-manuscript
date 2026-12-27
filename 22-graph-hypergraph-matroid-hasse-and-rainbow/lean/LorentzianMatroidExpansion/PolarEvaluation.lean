module
public import LorentzianMatroidExpansion.SeparatedProduct
public import LorentzianMatroidExpansion.CapGurvits
public import LorentzianMatroidExpansion.MasonNewton

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Capacity
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

theorem eval_pull (p : Table I) (d : ℕ) (A : J → Vec I) (x : Vec J) :
    eval (pull A p) d x = eval p d (imageVec A x) := by
  simp [eval, diag, mix_pull, pull, mix_nil]

theorem along_step (p : Table I) (x : Vec I) (n : ℕ) (s : Multiset I) :
    along p x (n+1) s = ∑ i, x i * along p x n (i ::ₘ s) := by
  rw [along,List.replicate_succ,mix_cons]
  rfl

variable (p : Table I) (q : Table J) (x : Vec I) (y : Vec J)

theorem sep_full (d n : ℕ) (s : Multiset (I ⊕ J)) (hs : d < (lhs s).card) :
    along (sep d p q) (Sum.elim x y) n s = 0 := by
  induction n generalizing s with
  | zero => simp [along,mix_nil,sep,hs.ne']
  | succ n ih =>
    rw [along_step]
    apply sum_eq_zero
    rintro (i|j) _
    · rw [ih _ (by simp; omega),mul_zero]
    · rw [ih _ (by simpa using hs),mul_zero]

/-- Polar evaluation interleaves the two lists of indices. The binomial
factor counts how many interleavings have the prescribed left degree. -/
theorem sep_interleave (n k d : ℕ) (s : Multiset (I ⊕ J)) (hs : (lhs s).card + k = d) :
    along (sep d p q) (Sum.elim x y) n s =
      (n.choose k : ℝ) * along p x k (lhs s) * along q y (n-k) (rhs s) := by
  induction n generalizing k s with
  | zero =>
    cases k with
    | zero => simp [along,mix_nil,sep,show (lhs s).card = d by omega]
    | succ k => simp [along,mix_nil,sep,show (lhs s).card ≠ d by omega]
  | succ n ih =>
    rw [along_step,Fintype.sum_sum_type]
    cases k with
    | zero =>
      simp only [Sum.elim_inl,Sum.elim_inr,sep_full p q x y d n (Sum.inl _ ::ₘ s)
        (by simp; omega),mul_zero,sum_const_zero,zero_add,show ∀ m : ℕ, m.choose 0 = 1 from fun _ => by simp,Nat.cast_one,
        one_mul,Nat.sub_zero]
      rw [along_step q]
      simp only [ih 0 (Sum.inr _ ::ₘ s) (by simpa using hs),rl,rr,show ∀ m : ℕ, m.choose 0 = 1 from fun _ => by simp,
        Nat.cast_one,one_mul,Nat.sub_zero,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    | succ k =>
      simp only [Sum.elim_inl,Sum.elim_inr,ih k (Sum.inl _ ::ₘ s) (by simp; omega),
        ih (k+1) (Sum.inr _ ::ₘ s) (by simpa using hs),ll,lr,rl,rr,Nat.choose_succ_succ,
        Nat.cast_add,Nat.succ_sub_succ_eq_sub]
      rw [add_mul, add_mul, along_step p]
      congr 1
      · simp only [mul_sum,sum_mul]
        exact sum_congr rfl fun i _ => by ring
      · by_cases he : n < k+1
        · simp [Nat.choose_eq_zero_of_lt he]
        rw [show n-k = n-(k+1)+1 by omega,along_step q]
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => by ring

theorem eval_sep (d e : ℕ) :
    eval (sep d p q) (d+e) (Sum.elim x y) = eval p d x * eval q e y := by
  have he := sep_interleave p q x y (d+e) d d 0 (by simp [lhs])
  have hc : ((d+e).choose d : ℝ) * d.factorial * e.factorial = (d+e).factorial := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d e))
  simp only [lhs,rhs,Multiset.filterMap_zero,Nat.add_sub_cancel_left,along] at he
  simp only [eval,diag,he]
  have hd : 0 < ((d+e).factorial : ℝ) := by positivity
  field_simp
  rw [← hc]
  ring

theorem eval_product [DecidableEq I] (p q : Table I) (d e : ℕ) (x : Vec I) :
    eval (multiply d p q) (d+e) x = eval p d x * eval q e x := by
  rw [multiply,eval_pull,← eval_sep p q x x]
  have hid : imageVec (fun i => Sum.elim (point i) (point i)) x = Sum.elim x x := by
    funext i
    cases i <;> simp [imageVec,point,mul_ite]
  rw [hid]

end LorentzianMatroidExpansion.Capacity
