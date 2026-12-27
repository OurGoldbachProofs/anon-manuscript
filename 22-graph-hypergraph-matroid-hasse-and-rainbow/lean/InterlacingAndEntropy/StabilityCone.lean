module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import InterlacingAndEntropy.EntropyMixedDefs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Mixed

open Finset Matrix Polynomial
open scoped ComplexOrder ComplexConjugate
variable {V : Type}

inductive Algebraic : (Matrix V V ℂ → ℂ) → Prop
  | const (c : ℂ) : Algebraic fun _ => c
  | entry (i j : V) : Algebraic fun M => M i j
  | add {f g} : Algebraic f → Algebraic g → Algebraic (fun M => f M + g M)
  | mul {f g} : Algebraic f → Algebraic g → Algebraic (fun M => f M * g M)

variable {F : Matrix V V ℂ → ℂ}

theorem Algebraic.slice (h : Algebraic F) (M A : Matrix V V ℂ) :
    ∃ p : ℂ[X], ∀ z : ℂ, F (M + z • A) = p.eval z := by
  induction h with
  | const c => exact ⟨C c, fun z => (eval_C).symm⟩
  | entry i j => exact ⟨C (M i j) + X * C (A i j), fun z => by simp; exact mul_comm _ _⟩
  | add _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨p + q, fun z => by simp only [hp, hq, eval_add]⟩
  | mul _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨p * q, fun z => by simp only [hp, hq, eval_mul]⟩

theorem Algebraic.diff (h : Algebraic F) (M A : Matrix V V ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => F (M + z • A)) 0 := by
  obtain ⟨p,hp⟩ := h.slice M A
  simp_rw [hp]
  exact (p.hasDerivAt _).differentiableAt

theorem Algebraic.direction (h : Algebraic F) (A : Matrix V V ℂ) :
    Algebraic (fun M => deriv (fun z : ℂ => F (M + z • A)) 0) := by
  induction h with
  | const c =>
    simp only [deriv_const']
    exact .const _
  | entry i j =>
    have he (M : Matrix V V ℂ) : deriv (fun z : ℂ => (M + z • A) i j) 0 = A i j := by
      simp
    simp_rw [he]
    exact .const _
  | @add f g hf hg ih jh =>
    have he (M : Matrix V V ℂ) := deriv_fun_add (hf.diff M A) (hg.diff M A)
    simp_rw [he]
    exact ih.add jh
  | @mul f g hf hg ih jh =>
    have he (M : Matrix V V ℂ) := deriv_fun_mul (hf.diff M A) (hg.diff M A)
    simp_rw [he, zero_smul, add_zero]
    exact (ih.mul hg).add (hf.mul jh)

theorem Algebraic.apply_step (h : Algebraic F) (A : Matrix V V ℂ) :
    Algebraic (step A F) := by
  unfold step
  simpa only [neg_one_mul, sub_eq_add_neg] using
    h.add ((Algebraic.const (-1)).mul (h.direction A))

theorem alg_sum {ι : Type} (s : Finset ι) (g : ι → Matrix V V ℂ → ℂ)
    (h : ∀ i, Algebraic (g i)) : Algebraic (fun M => ∑ i ∈ s, g i M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem alg_prod {ι : Type} (s : Finset ι) (g : ι → Matrix V V ℂ → ℂ)
    (h : ∀ i, Algebraic (g i)) : Algebraic (fun M => ∏ i ∈ s, g i M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

variable [Fintype V] [DecidableEq V]

theorem mixed_algebraic (l : List (Matrix V V ℂ)) : Algebraic (mixed l) := by
  induction l with
  | nil =>
    rw [mixed_nil, show (Matrix.det : Matrix V V ℂ → ℂ) =
        (fun M => ∑ σ, (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M (σ i) i)
        from funext Matrix.det_apply']
    exact alg_sum _ _ fun σ => (Algebraic.const _).mul
      (alg_prod univ (fun i M => M (σ i) i) fun i => .entry _ _)
  | cons A _ ih => exact ih.apply_step A

omit [Fintype V] [DecidableEq V] in
theorem reciprocal_sum (s : Multiset ℂ) (h : ∀ x ∈ s, x.im < 0) :
    (s.map fun x => (1:ℂ) / (0 - x)).sum = 0 ∨
    (s.map fun x => (1:ℂ) / (0 - x)).sum.im < 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    right
    have ha := h a (Multiset.mem_cons_self _ _)
    have hh : ((1:ℂ) / (0 - a)).im < 0 := by
      rw [one_div, Complex.inv_im, Complex.sub_im, Complex.zero_im]
      apply div_neg_of_neg_of_pos (by linarith)
      apply Complex.normSq_pos.mpr
      simp
      exact fun e => by simp [e] at ha
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    rcases ih (fun x hx => h _ (Multiset.mem_cons_of_mem hx)) with he | ht
    · simpa only [he, Complex.zero_im, add_zero] using
        (show ((1:ℂ) / (0-a)).im + (0:ℂ).im < 0 by simpa using hh)
    · exact add_neg hh ht

omit [Fintype V] [DecidableEq V] in
theorem one_minus (p : ℂ[X]) (hp : ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0) :
    p.eval 0 - p.derivative.eval 0 ≠ 0 := by
  have h0 := hp 0 (by simp)
  have hn : p ≠ 0 := by intro e; simp [e] at h0
  have h := reciprocal_sum p.roots fun x hx =>
    lt_of_not_ge fun hh => hp x hh ((mem_roots hn).mp hx)
  rw [← (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero h0] at h
  intro he
  rw [← sub_eq_zero.mp he, div_self h0] at h
  simp at h

def Above (M : Matrix V V ℂ) := ∀ x : V → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ M *ᵥ x).im

omit [DecidableEq V] in
theorem shift {M A : Matrix V V ℂ} (h : Above M) (ha : A.PosSemidef)
    {t : ℂ} (ht : 0 ≤ t.im) : Above (M + t • A) := by
  intro x hx
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg x)
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_im, Complex.mul_im, ← hi, mul_zero, zero_add]
  exact add_pos_of_pos_of_nonneg (h x hx) (mul_nonneg ht hr)

theorem mixed_ne (l : List (Matrix V V ℂ)) (hp : ∀ A ∈ l, A.PosSemidef)
    {M : Matrix V V ℂ} (hm : Above M) : mixed l M ≠ 0 := by
  induction l generalizing M with
  | nil =>
    rw [mixed_nil]
    intro he
    obtain ⟨x, hx, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have := hm x hx
    simp [h] at this
  | cons A l ih =>
    obtain ⟨p,hp'⟩ := (mixed_algebraic l).slice M A
    have h := one_minus p fun z hz => by
      rw [← hp']
      exact ih (fun B hB => hp B (List.mem_cons_of_mem _ hB))
        (shift hm (hp A List.mem_cons_self) hz)
    have e : mixed l M = p.eval 0 := by simpa using hp' 0
    rw [mixed_cons, step, e, funext hp', p.deriv]
    exact h

theorem above_scalar (z : ℂ) (hz : 0 < z.im) :
    Above (z • (1 : Matrix V V ℂ)) := by
  intro x hx
  obtain ⟨hr,hi⟩ := Complex.pos_iff.mp
    ((PosDef.one : (1 : Matrix V V ℂ).PosDef).dotProduct_mulVec_pos hx)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im, ← hi, mul_zero, zero_add]
  exact mul_pos hz hr

end InterlacingAndEntropy.Mixed
