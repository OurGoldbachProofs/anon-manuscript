import GraphMatroidZenithCore.FourBase

namespace GraphMatroidZenith
open GraphMatroidApex

variable {F : Type*} [Field F]

noncomputable def fAtom (V : ℕ → F) (n : ℕ) : F :=
  if n = 0 then 0 else n.factorization.prod fun p k => (V p)^k

theorem fAtom_zero (V : ℕ → F) : fAtom V 0 = 0 := by simp [fAtom]
theorem fAtom_one (V : ℕ → F) : fAtom V 1 = 1 := by simp [fAtom]
theorem fAtom_prime (V : ℕ → F) {n : ℕ} (h : n.Prime) : fAtom V n = V n := by
  rw [fAtom, ite_eq_right h.ne_zero, h.factorization, Finsupp.prod_single_index (by simp), pow_one]

theorem fAtom_mul (V : ℕ → F) (m n : ℕ) : fAtom V (m*n) = fAtom V m * fAtom V n := by
  by_cases hm : m=0
  · simp [hm, fAtom_zero]
  by_cases hn : n=0
  · simp [hn, fAtom_zero]
  unfold fAtom
  rw [ite_eq_right (mul_ne_zero hm hn),ite_eq_right hm,ite_eq_right hn,Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)

noncomputable def fEval (V : ℕ → F) (l : List ℕ) := (l.map (fAtom V)).sum

theorem fEval_nil (V : ℕ → F) : fEval V [] = 0 := by simp [fEval]
theorem fEval_cons (V : ℕ → F) (a : ℕ) (l : List ℕ) :
    fEval V (a::l) = fAtom V a + fEval V l := by simp [fEval]
theorem fEval_append (V : ℕ → F) (a b : List ℕ) :
    fEval V (a++b) = fEval V a + fEval V b := by simp [fEval]

def fTimes (c : ℕ) (l : List ℕ) := l.map fun x => c*x
def fCross (l r : List ℕ) := l.flatMap fun x => fTimes x r

theorem fEval_times (V : ℕ → F) (a : ℕ) (l : List ℕ) :
    fEval V (fTimes a l) = fAtom V a * fEval V l := by
  induction l with
  | nil => simp [fTimes, fEval_nil]
  | cons b l ih =>
    change fEval V (a*b::fTimes a l) = _
    rw [fEval_cons, fEval_cons, fAtom_mul, ih, mul_add]

theorem fEval_cross (V : ℕ → F) (l r : List ℕ) :
    fEval V (fCross l r) = fEval V l * fEval V r := by
  induction l with
  | nil => simp [fCross, fEval_nil]
  | cons b l ih =>
    change fEval V (fTimes b r ++ fCross l r) = _
    rw [fEval_append, fEval_times, ih, fEval_cons, add_mul]

def fReduce : ℕ → ℕ → List ℕ
  | 0,n => [n]
  | k+1,n => if n = 0 then [] else if n % 8 = 0 then fReduce k (n/8)
             else if n % 4 = 0 then [n/4,2*(n/4)] else [n]

variable [CharP F 2]
theorem fReduce_eval (V : ℕ → F) (ht : V 2 ^ 2 + V 2 + 1 = 0) (k n : ℕ) :
    fEval V (fReduce k n) = fAtom V n := by
  induction k generalizing n with
  | zero => simp [fReduce, fEval_cons, fEval_nil]
  | succ k ih =>
    rw [fReduce]
    split
    · subst n
      rw [fEval_nil, fAtom_zero]
    split
    · rename_i h
      rw [ih]
      conv => rhs; rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
      rw [fAtom_mul, show 8=(2:ℕ)*(2*2) by decide, fAtom_mul, fAtom_mul, fAtom_prime V Nat.prime_two]
      grind
    split
    · rename_i h
      rw [fEval_cons, fEval_cons, fEval_nil, add_zero]
      conv => rhs; rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
      rw [fAtom_mul, fAtom_mul, show 4=(2:ℕ)*2 by decide, fAtom_mul, fAtom_prime V Nat.prime_two]
      grind
    · simp [fEval_cons, fEval_nil]

def fPairs : List ℕ → Bool
  | [] => true
  | [_] => false
  | a::b::l => a == b && fPairs l

theorem fPairs_eval (V : ℕ → F) (l : List ℕ) (h : fPairs l = true) :
    fEval V l = 0 := by
  induction l using fPairs.induct with
  | case1 => exact fEval_nil _
  | case2 => contradiction
  | case3 a b l ih =>
    simp only [fPairs, Bool.and_eq_true, beq_iff_eq] at h
    rw [fEval_cons, fEval_cons, ih h.2, h.1]
    grind

def fMerge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l++r
  | _+1, [], r => r
  | _+1, l, [] => l
  | k+1, x::l, y::r =>
    if x = y then fMerge k l r
    else if x < y then x :: fMerge k l (y::r)
    else y :: fMerge k (x::l) r

theorem fMerge_eval (V : ℕ → F) (k : ℕ) (l r : List ℕ) :
    fEval V (fMerge k l r) = fEval V l + fEval V r := by
  induction k generalizing l r with
  | zero => exact fEval_append V l r
  | succ k ih =>
    cases l with
    | nil => simp [fMerge, fEval_nil]
    | cons x l =>
      cases r with
      | nil => simp [fMerge, fEval_nil]
      | cons y r =>
        rw [fMerge]
        split
        · rw [ih, fEval_cons, fEval_cons]
          grind
        split
        · rw [fEval_cons, ih, fEval_cons V x, add_assoc]
        · rw [fEval_cons, ih, fEval_cons V y]
          ring

def fSorted : List ℕ → List ℕ
  | [] => []
  | n::l => fMerge 2 (fReduce 4 n) (fSorted l)

def fPairsStep : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a::b::l => fMerge 4096 a b :: fPairsStep l

def fStack : ℕ → List (List ℕ) → List ℕ
  | 0,l => l.flatten
  | k+1,l => fStack k (fPairsStep l)

theorem fSorted_eval (V : ℕ → F) (ht : V 2 ^ 2 + V 2 + 1 = 0) (l : List ℕ) :
    fEval V (fSorted l) = fEval V l := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [fSorted, fMerge_eval, fReduce_eval V ht, ih, fEval_cons]

theorem fPairsStep_eval (V : ℕ → F) (l : List (List ℕ)) :
    fEval V (fPairsStep l).flatten = fEval V l.flatten := by
  induction l using fPairsStep.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b l ih =>
    rw [fPairsStep, List.flatten_cons, List.flatten_cons, List.flatten_cons, fEval_append,
      fMerge_eval, ih, fEval_append, fEval_append, add_assoc]

theorem fStack_eval (V : ℕ → F) (k : ℕ) (l : List (List ℕ)) :
    fEval V (fStack k l) = fEval V l.flatten := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [fStack, ih, fPairsStep_eval]

def fCheck (l : List ℕ) := fPairs (fStack 16 (l.map (fReduce 4)))

theorem fCheck_eval (V : ℕ → F) (ht : V 2 ^ 2 + V 2 + 1 = 0)
    (l : List ℕ) (h : fCheck l = true) : fEval V l = 0 := by
  have he := fPairs_eval V (fStack 16 (l.map (fReduce 4))) h
  rw [fStack_eval] at he
  have h₁ : fEval V (l.map (fReduce 4)).flatten = fEval V l := by
    clear h he
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.flatten_cons, fEval_append, fReduce_eval V ht, ih, fEval_cons]
  exact h₁.symm.trans he

end GraphMatroidZenith
