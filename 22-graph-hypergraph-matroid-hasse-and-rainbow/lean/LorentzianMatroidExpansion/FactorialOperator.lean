module
public import LorentzianMatroidExpansion.RecoverSupport
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def multiFact (s : Multiset I) : ℝ := ∏ i, ((s.count i).factorial : ℝ)
def normalize (p : Table I) : Table I := fun s => p s / multiFact s

theorem mf_pos (s : Multiset I) : 0 < multiFact s :=
  prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _

theorem mf_cons (i : I) (s : Multiset I) :
    multiFact (i ::ₘ s) = ((s.count i : ℝ) + 1) * multiFact s := by
  have e : ∀ j : I, (((i ::ₘ s).count j).factorial : ℝ) =
      (if j = i then (s.count j : ℝ) + 1 else 1) * ((s.count j).factorial : ℝ) := by
    intro j
    by_cases h : j = i
    · subst j; simp [Nat.factorial_succ]
    simp [h]
  simp only [multiFact,e,prod_mul_distrib]
  rw [prod_ite_eq',ite_eq_left (mem_univ _)]

theorem OnePos.decrease {A B : Kernel I} (h : OnePos A) (ha : Symm A) (hb : Symm B)
    (hoff : ∀ i j, i ≠ j → B i j = A i j) (hdiag : ∀ i, B i i ≤ A i i) : OnePos B := by
  rw [one_iff_no_plane hb]
  intro x y hp
  apply (one_iff_no_plane ha).mp h x y
  intro a b hab
  refine lt_of_lt_of_le (hp a b hab) (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · subst j
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdiag i) (mul_self_nonneg _)
  rw [hoff _ _ hij]

theorem Lorentzian.normalize {d : ℕ} {p : Table I} (hp : Lorentzian d p) :
    Lorentzian d (normalize p) where
  nn s := div_nonneg (hp.nn s) (mf_pos _).le
  exch s t i hs ht h1 h2 hi := by
    obtain ⟨j,hj,h⟩ := hp.exch s t i hs ht ((div_pos_iff_of_pos_right (mf_pos _)).mp h1)
      ((div_pos_iff_of_pos_right (mf_pos _)).mp h2) hi
    exact ⟨j,hj,div_pos h (mf_pos _)⟩
  test s hs := by
    let v : Vec I := fun i => ((s.count i : ℝ) + 1)⁻¹
    apply ((hp.test s hs).diag v |>.scale (inv_nonneg.mpr (mf_pos s).le)).decrease
      _ (hsymmetric _ _)
    · intro i j hij
      simp only [hess, LorentzianMatroidExpansion.normalize, mf_cons,
        Multiset.count_cons_of_ne hij,v, div_eq_mul_inv, mul_inv_rev]
      ring
    · intro i
      simp only [hess, LorentzianMatroidExpansion.normalize, mf_cons,
        Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, v]
      have hm := mf_pos s
      field_simp
      nlinarith only [hp.nn (i ::ₘ i ::ₘ s)]
    intro i j
    dsimp only
    rw [hsymmetric p s i j]
    ring

end LorentzianMatroidExpansion
