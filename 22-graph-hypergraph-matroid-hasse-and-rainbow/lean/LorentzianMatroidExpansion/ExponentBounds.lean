module
public import LorentzianMatroidExpansion.FactorialOperator
public import LorentzianMatroidExpansion.CapPermanent
public import Mathlib.Data.Fintype.Option

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
    {d : ℕ} {p : Table I}

def boxed (b : I → ℕ) (p : Table I) : Table I := fun s =>
  if ∀ i, s.count i ≤ b i then p s else 0

theorem boxed_pos (b : I → ℕ) (s : Multiset I) :
    0 < boxed b p s ↔ (∀ i, s.count i ≤ b i) ∧ 0 < p s := by
  unfold boxed
  split <;> simp_all

theorem Lorentzian.box (hp : Lorentzian d p) (b : I → ℕ) : Lorentzian d (boxed b p) where
  nn s := by unfold boxed; split; exact hp.nn _; exact le_rfl
  exch s t i hs ht hi h hi' := by
    obtain ⟨hu,hi⟩ := (boxed_pos _ _).mp hi
    obtain ⟨hv,h⟩ := (boxed_pos _ _).mp h
    obtain ⟨j,hj,h⟩ := hp.exch s t i hs ht hi h hi'
    refine ⟨j,hj,(boxed_pos _ _).mpr ⟨fun k => ?_,h⟩⟩
    by_cases e : k = j
    · subst k; rw [Multiset.count_cons_self]; exact hj.trans_le (hv j)
    rw [Multiset.count_cons_of_ne e]
    exact (Multiset.count_le_count_cons k i s).trans (hu k)
  test s hs := by
    by_cases h : ∀ i, s.count i ≤ b i
    · let v : Vec I := fun i => if s.count i < b i then 1 else 0
      apply ((hp.test _ hs).diag v).decrease _ (hsymmetric _ _)
      · intro i j hij
        have e : (∀ k, (i ::ₘ j ::ₘ s).count k ≤ b k) ↔ s.count i < b i ∧ s.count j < b j := by
          constructor
          · intro h'
            exact ⟨by simpa [Multiset.count_cons,hij] using h' i,
              by simpa [Multiset.count_cons,Ne.symm hij] using h' j⟩
          rintro ⟨a,c⟩ k
          by_cases hi : k = i
          · subst k; simpa [Multiset.count_cons,hij] using a
          by_cases hj : k = j
          · subst k; simpa [Multiset.count_cons,hi] using c
          simpa [Multiset.count_cons,hi,hj] using h k
        simp only [hess,boxed,e,v]
        split_ifs <;> first | ring1 | tauto
      · intro i
        simp only [hess,boxed,v]
        split_ifs with a c
        · simp
        · have z := a i
          simp only [Multiset.count_cons_self] at z
          omega
        · simpa using hp.nn (i ::ₘ i ::ₘ s)
        · simp
      intro i j
      dsimp only
      rw [hsymmetric p s i j]
      ring
    have e : hess (boxed b p) s = fun _ _ => 0 := by
      funext i j
      have z : ¬∀ k, (i ::ₘ j ::ₘ s).count k ≤ b k := fun hk => h fun k =>
        (Multiset.count_le_count_cons k j s).trans
          ((Multiset.count_le_count_cons k i _).trans (hk k))
      simp [hess,boxed,z]
    rw [e]
    exact one_zero

open Capacity

variable {J : Type} [Fintype J] [DecidableEq J]

/-- One variable for each occupied column and one for omissions. -/
def board (M : I → J → ℝ) (j : Option J) : Vec I := fun i => j.elim 1 (M i)

def rook (M : I → J → ℝ) : Table (Option J) :=
  boxed (fun j => j.elim (Fintype.card I) (fun _ => 1)) (pull (board M) distinctTable)

omit [DecidableEq J] in
theorem board_product (M : I → J → ℝ) (x : Vec (Option J)) :
    Capacity.eval (pull (board M) distinctTable) (Fintype.card I) x =
      ∏ i, (x none + ∑ j, x (some j) * M i j) := by
  have e : Capacity.eval (pull (board M) distinctTable) (Fintype.card I) x =
      ∏ i, imageVec (board M) x i := by
    rw [← distinct_value]
    simp [Capacity.eval,Capacity.diag,mix_pull,pull,mix_nil]
  rw [e]
  simp [imageVec,Fintype.sum_option,board]

theorem rook_formula (M : I → J → ℝ) (s : Multiset (Option J)) (hs : s.card = Fintype.card I) :
    rook M s = if ∀ j, s.count (some j) ≤ 1 then pull (board M) distinctTable s else 0 := by
  have a := (Multiset.count_le_card none s).trans hs.le
  simp [rook,boxed,Option.forall,a]

theorem rook_lorentzian {M : I → J → ℝ} (h : ∀ i j, 0 ≤ M i j) :
    Lorentzian (Fintype.card I) (rook M) := by
  apply Lorentzian.box
  apply (distinct_lorentzian _).change
  rintro (_|j) i
  · exact zero_le_one
  exact h i j

/-- Identify the occupied-column variables. -/
def rookBinary (M : I → J → ℝ) : Table Bool :=
  pull (fun b j => if j.isSome = b then 1 else 0) (rook M)

theorem rook_binary {M : I → J → ℝ} (h : ∀ i j, 0 ≤ M i j) :
    Lorentzian (Fintype.card I) (rookBinary M) := by
  apply (rook_lorentzian h).change
  intro b j
  split <;> norm_num

end LorentzianMatroidExpansion
