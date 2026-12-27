module
public import LorentzianMatroidExpansion.Substitutions
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Multiset.Filter

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

/-! Products in disjoint alphabets. A monomial must have the prescribed bidegree. -/
variable {I J : Type}

def lhs (s : Multiset (I ⊕ J)) := s.filterMap Sum.getLeft?
def rhs (s : Multiset (I ⊕ J)) := s.filterMap Sum.getRight?

@[simp] theorem ll (s : Multiset (I ⊕ J)) (i : I) :
    lhs (Sum.inl i ::ₘ s) = i ::ₘ lhs s :=
  Multiset.filterMap_cons_some _ _ _ rfl
@[simp] theorem lr (s : Multiset (I ⊕ J)) (i : I) :
    rhs (Sum.inl i ::ₘ s) = rhs s :=
  Multiset.filterMap_cons_none _ _ rfl
@[simp] theorem rr (s : Multiset (I ⊕ J)) (j : J) :
    rhs (Sum.inr j ::ₘ s) = j ::ₘ rhs s :=
  Multiset.filterMap_cons_some _ _ _ rfl
@[simp] theorem rl (s : Multiset (I ⊕ J)) (j : J) :
    lhs (Sum.inr j ::ₘ s) = lhs s :=
  Multiset.filterMap_cons_none _ _ rfl

theorem split_size (s : Multiset (I ⊕ J)) : (lhs s).card + (rhs s).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [lhs,rhs]
  | cons a s ih => cases a <;> simp <;> omega

def sep (d : ℕ) (p : Table I) (q : Table J) : Table (I ⊕ J) := fun s =>
  if (lhs s).card = d then p (lhs s) * q (rhs s) else 0

variable [DecidableEq I] [DecidableEq J] {d e : ℕ} {p : Table I} {q : Table J}

@[simp] theorem lc (s : Multiset (I ⊕ J)) (i : I) :
    (lhs s).count i = s.count (Sum.inl i) := by
  induction s using Multiset.induction_on with
  | empty => simp [lhs]
  | cons a s ih => cases a <;> simp [Multiset.count_cons,ih]

@[simp] theorem rc (s : Multiset (I ⊕ J)) (i : J) :
    (rhs s).count i = s.count (Sum.inr i) := by
  induction s using Multiset.induction_on with
  | empty => simp [rhs]
  | cons a s ih => cases a <;> simp [Multiset.count_cons,ih]

theorem sep_exchange (hn : NN p) (hn' : NN q) (hp : MConvex d p) (hq : MConvex e q) :
    MConvex (d+e) (sep d p q) := by
  intro s t a hs ht hx hy ha
  unfold sep at hx hy ⊢
  split at hx <;> rename_i h₁
  case isFalse => exact False.elim ((lt_irrefl _) hx)
  split at hy <;> rename_i h₂
  case isFalse => exact False.elim ((lt_irrefl _) hy)
  have h₃ := split_size s
  have h₄ := split_size t
  cases a with
  | inl i =>
    simp only [ll, lr, Multiset.card_cons] at h₁ hx
    obtain ⟨j,hj,h⟩ := hp _ _ i h₁ h₂ (pos_of_mul_pos_left hx (hn' _))
      (pos_of_mul_pos_left hy (hn' _)) (by simpa using ha)
    exact ⟨Sum.inl j, by simpa using hj, by
      simpa [h₁] using mul_pos h (pos_of_mul_pos_right hx (hn _))⟩
  | inr i =>
    simp only [rl, rr] at h₁ hx
    obtain ⟨j,hj,h⟩ := hq (rhs s) (rhs t) i (by omega) (by omega)
      (pos_of_mul_pos_right hx (hn _)) (pos_of_mul_pos_right hy (hn _)) (by simpa using ha)
    exact ⟨Sum.inr j, by simpa using hj, by
      simpa [h₁] using mul_pos (pos_of_mul_pos_left hx (hn' _)) h⟩

variable [Fintype I] [Fintype J]

theorem Lorentzian.separated (hp : Lorentzian d p) (hq : Lorentzian e q) :
    Lorentzian (d+e) (sep d p q) where
  nn s := by unfold sep; split; exact mul_nonneg (hp.nn _) (hq.nn _); exact le_rfl
  exch := sep_exchange hp.nn hq.nn hp.exch hq.exch
  test s hs := by
    have hc := split_size s
    by_cases hd : (lhs s).card + 2 = d
    · apply ((hp.test (lhs s) hd).scale (hq.nn (rhs s))).transfer (fun x i => x (.inl i))
      intro x y
      have e₁ : (lhs s).card + 1 ≠ d := by omega
      have e₂ : (lhs s).card ≠ d := by omega
      simp [form,Fintype.sum_sum_type,hess,sep,e₁,e₂,hd,mul_comm (q (rhs s))]
    by_cases he : (lhs s).card = d
    · apply ((hq.test (rhs s) (by omega)).scale (hp.nn (lhs s))).transfer (fun x i => x (.inr i))
      intro x y
      simp [form,Fintype.sum_sum_type,hess,sep,he]
      omega
    by_cases hm : (lhs s).card + 1 = d
    · let w : Vec (I ⊕ J) := Sum.elim (fun i => p (i ::ₘ lhs s)) (fun _ => 0)
      apply one_of_cut (hsymmetric _ _) (functional w)
      intro x hx
      have z : ∑ i, p (i ::ₘ lhs s) * x (.inl i) = 0 := by
        change ∑ i, w i * x i = 0 at hx
        simpa [w, Fintype.sum_sum_type] using hx
      have eq : form (hess (sep d p q) s) x x =
          (∑ i, p (i ::ₘ lhs s) * x (.inl i)) * (∑ j, q (j ::ₘ rhs s) * x (.inr j)) +
          (∑ j, q (j ::ₘ rhs s) * x (.inr j)) * (∑ i, p (i ::ₘ lhs s) * x (.inl i)) := by
        simp only [sum_mul]
        simp only [form, hess, Fintype.sum_sum_type, sep, ll, lr, rl, rr, Multiset.card_cons,
          show d + 1 ≠ d by omega, hm, he, ↓reduceIte, zero_mul,
          sum_const_zero, zero_add, add_zero, mul_sum]
        exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
          (sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring)
      rw [eq,z]; simp
    intro x y hx
    simp [form,hess,Fintype.sum_sum_type,sep,he,hm,hd] at hx

/-- Identify the two copies of each variable after taking the separated product. -/
def multiply (d : ℕ) (p q : Table I) : Table I :=
  pull (fun i => Sum.elim (point i) (point i)) (sep d p q)

theorem Lorentzian.product {g : Table I} (hp : Lorentzian d p) (hg : Lorentzian e g) :
    Lorentzian (d+e) (multiply d p g) := by
  apply (hp.separated hg).change
  intro i a
  cases a <;> simp [point] <;> split <;> norm_num

end LorentzianMatroidExpansion
