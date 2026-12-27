module

public import CharTwoPadicLittlewoodNumberWalls.PlwSquare
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]



/-- All binary unfolding instructions, in zero-based indexing. -/
def Folding (U : ℕ → ℕ → K) (a : ℕ → K) : Prop :=
  (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ k i, U k (2*i+1) = U (k+1) i) ∧
    (∀ k i, U k (4*i) = a k) ∧ (∀ k i, U k (4*i+2) = a k + 1)

def fourTerms (S : ℕ → K) (s p : ℕ) : K :=
  S s + S (s+p) + S (s+2*p) + S (s+3*p)

theorem fold_even_period {U : ℕ → ℕ → K} {a : ℕ → K} (h : Folding U a) (k j p : ℕ) :
    U k (2*j+4*p) = U k (2*j) := by
  rcases Nat.even_or_odd j with ⟨i,hi⟩ | ⟨i,hi⟩
  · rw [show 2*j+4*p=4*(i+p) by omega, show 2*j=4*i by omega, h.2.2.1, h.2.2.1]
  · rw [show 2*j+4*p=4*(i+p)+2 by omega, show 2*j=4*i+2 by omega, h.2.2.2, h.2.2.2]

variable [CharP K 2]

theorem binary_choice {a b : K} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a = b ∨ a = b + 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

variable {U : ℕ → ℕ → K} {a : ℕ → K}

/-- Find a pair of consecutive even-place letters satisfying the middle constraint. -/
theorem fold_pair (h : Folding U a) (k : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧ U (k+2) (m-1) = U (k+2) m ∧
      U (k+1) (2*m) = U (k+2) m + 1 := by
  obtain ⟨hb, hs, h0, h1⟩ := h
  have A : U (k+2) 0 = a (k+2) := h0 _ 0
  have B : U (k+2) 1 = a (k+3) := (hs (k+2) 0).trans (h0 _ 0)
  have C : U (k+2) 2 = a (k+2)+1 := h1 _ 0
  have D : U (k+2) 3 = a (k+4) :=
    (hs (k+2) 1).trans ((hs (k+3) 0).trans (h0 _ 0))
  have E : U (k+2) 4 = a (k+2) := h0 _ 1
  rcases binary_choice (hb (k+1)) (hb (k+2)) with he | he
  · rcases binary_choice (hb (k+3)) (hb (k+2)) with hf | hf
    · refine ⟨1, by decide, by decide, A.trans (B.trans hf).symm, ?_⟩
      exact (h1 (k+1) 0).trans (congrArg (· + 1) (he.trans (B.trans hf).symm))
    · refine ⟨2, by decide, by decide, (B.trans hf).trans C.symm, ?_⟩
      change U (k+1) (4*1) = U (k+2) 2 + 1
      rw [h0, he, C, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rcases binary_choice (hb (k+4)) (hb (k+2)) with hf | hf
    · refine ⟨4, by decide, by decide, (D.trans hf).trans E.symm, ?_⟩
      exact (h0 (k+1) 2).trans (he.trans (congrArg (· + 1) E.symm))
    · refine ⟨3, by decide, by decide, C.trans (D.trans hf).symm, ?_⟩
      exact (h1 (k+1) 1).trans (congrArg (· + 1) (he.trans (D.trans hf).symm))

theorem four_cancel (x y : K) : (x+1)+y+x+(y+1) = 0 := by
  linear_combination CharTwo.add_self_eq_zero x + CharTwo.add_self_eq_zero y +
    CharTwo.add_self_eq_zero (1 : K)

theorem fold_seed (h : Folding U a) (k : ℕ) :
    ∃ s : ℕ, s ≤ 14 ∧ ∀ i < 4, fourTerms (U k) (s+i) 1 = 0 := by
  obtain ⟨m, hm, hm', e, f⟩ := fold_pair h k
  let s := 4*m-2
  have hs : s = 4*m-2 := rfl
  obtain ⟨_, h1, h2, h3⟩ := h
  have a0 : U k s = a k + 1 := by rw [show s = 4*(m-1)+2 by omega, h3]
  have a1 : U k (s+1) = U (k+2) m := by
    rw [show s+1 = 2*(2*(m-1)+1)+1 by omega, h1, h1, e]
  have a2 : U k (s+2) = a k := by rw [show s+2 = 4*m by omega, h2]
  have a3 : U k (s+3) = U (k+2) m + 1 := by
    rw [show s+3 = 2*(2*m)+1 by omega, h1, f]
  have a4 : U k (s+4) = a k + 1 := by rw [show s+4 = 4*m+2 by omega, h3]
  have a5 : U k (s+5) = U (k+2) m := by
    rw [show s+5 = 2*(2*m+1)+1 by omega, h1, h1]
  have a6 : U k (s+6) = a k := by rw [show s+6 = 4*(m+1) by omega, h2]
  refine ⟨s, by omega, fun i hi => ?_⟩
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [fourTerms, Nat.add_assoc, Nat.mul_one, Nat.reduceAdd, Nat.add_zero,
      a0, a1, a2, a3, a4, a5, a6] <;>
    linear_combination four_cancel (a k) (U (k+2) m)


theorem fold_lift (h : Folding U a) {k s p : ℕ}
    (hz : ∀ i < 4*p, fourTerms (U (k+1)) (s+i) p = 0) :
    ∀ i < 4*(2*p), fourTerms (U k) (2*s+i) (2*p) = 0 := by
  intro i hi
  rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
  · unfold fourTerms
    rw [show 2*s+i+3*(2*p) = 2*(s+j+p)+4*p by omega,
      show 2*s+i+2*(2*p) = 2*(s+j)+4*p by omega,
      show 2*s+i+2*p = 2*(s+j+p) by omega, show 2*s+i = 2*(s+j) by omega,
      fold_even_period h, fold_even_period h]
    linear_combination CharTwo.add_self_eq_zero (U k (2*(s+j))) +
      CharTwo.add_self_eq_zero (U k (2*(s+j+p)))
  · unfold fourTerms
    rw [show 2*s+i+3*(2*p) = 2*(s+j+3*p)+1 by omega,
      show 2*s+i+2*(2*p) = 2*(s+j+2*p)+1 by omega,
      show 2*s+i+2*p = 2*(s+j+p)+1 by omega, show 2*s+i = 2*(s+j)+1 by omega,
      h.2.1, h.2.1, h.2.1, h.2.1]
    exact hz j (by omega)

theorem fold_dilated (h : Folding U a) (k r : ℕ) :
    ∃ s : ℕ, s ≤ 14*2^r ∧ ∀ i < 4*2^r, fourTerms (U k) (s+i) (2^r) = 0 := by
  induction r generalizing k with
  | zero => simpa using fold_seed h k
  | succ r ih =>
    obtain ⟨s,hs,hz⟩ := ih (k+1)
    rw [pow_succ']
    exact ⟨2*s, by omega, fold_lift h hz⟩

theorem folding_littlewood (h : Folding U a) (B : ℕ) : ¬ Bounded (U 0) B := by
  have hp : B < 2^B := Nat.lt_two_pow_self
  obtain ⟨s, _, hz⟩ := fold_dilated h 0 B
  let p := 2^B
  have pos : B < p := hp
  let d := 3*p
  let e (x : ℕ) (i : Fin (d+1)) : K := if i.val = x then 1 else 0
  let q : Fin (d+1) → K := fun i => e 0 i + e p i + e (2*p) i + e (3*p) i
  have hq : q ≠ 0 := by
    intro he
    have h0 := congrFun he 0
    simp [q, e, show 0 ≠ p by omega, show 0 ≠ 2*p by omega,
      show 0 ≠ 3*p by omega] at h0
  intro hb
  obtain ⟨i,hi,hne⟩ := hb s d q hq
  have one (x : ℕ) (hx : x ≤ d) :
      (∑ j : Fin (d+1), U 0 (s+i+j.val) * e x j) = U 0 (s+i+x) := by
    rw [Finset.sum_eq_single_of_mem (⟨x, by omega⟩ : Fin (d+1)) (Finset.mem_univ _)]
    · simp [e]
    · intro j _ hj
      have hne' : j.val ≠ x := fun hval => hj (Fin.ext hval)
      simp [e, hne']
  apply hne
  simp only [q, mul_add, Finset.sum_add_distrib]
  rw [one 0 (by omega), one p (by unfold d; omega), one (2*p) (by unfold d; omega),
    one (3*p) le_rfl, Nat.add_zero]
  exact hz i (by change i < 4*p; unfold d at hi; omega)

end Plw
