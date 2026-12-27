module

public import InterlacingAndEntropy.StabilityCone

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed

open Finset Matrix Polynomial

variable {V : Type}

/-- A degree filtration retaining the leading homogeneous form, including
the case when specialization makes that form vanish. -/
inductive Pencil : ℕ → (Matrix V V ℂ → ℂ) → (Matrix V V ℂ → ℂ) → Prop
  | const (c : ℂ) : Pencil 0 (fun _ => c) (fun _ => c)
  | lower (n : ℕ) (c : ℂ) : Pencil (n+1) (fun _ => c) (fun _ => 0)
  | entry (i j : V) : Pencil 1 (fun M => M i j) (fun A => A i j)
  | add {n f g F G} : Pencil n f F → Pencil n g G →
      Pencil n (fun M => f M + g M) (fun A => F A + G A)
  | mul {m n f g F G} : Pencil m f F → Pencil n g G →
      Pencil (m+n) (fun M => f M * g M) (fun A => F A * G A)

variable {n : ℕ} {f F : Matrix V V ℂ → ℂ}

theorem Pencil.algebraic (h : Pencil n f F) : Algebraic f := by
  induction h with
  | const _ | lower _ _ => exact .const _
  | entry _ _ => exact .entry _ _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

theorem Pencil.slice (h : Pencil n f F) (M A : Matrix V V ℂ) :
    ∃ p : ℂ[X], (∀ z : ℂ, f (M + z • A) = p.eval z) ∧ p.natDegree ≤ n ∧ p.coeff n = F A := by
  induction h with
  | const c => exact ⟨C c, fun _ => eval_C.symm, (natDegree_C _).le, by simp⟩
  | lower n c => exact ⟨C c, fun _ => eval_C.symm, by simp, by simp⟩
  | entry i j =>
    refine ⟨C (M i j) + X * C (A i j), fun z => by simp; exact mul_comm _ _, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le (by simp)
        ((natDegree_mul_C_le _ _).trans natDegree_X.le)
    · rw [coeff_add, coeff_C, coeff_X_mul _ 0]
      simp
  | add _ _ ih jh =>
    obtain ⟨p,hp,dp,cp⟩ := ih
    obtain ⟨q,hq,dq,cq⟩ := jh
    exact ⟨p+q, fun z => by simp only [hp,hq,eval_add], natDegree_add_le_of_degree_le dp dq,
      by rw [coeff_add, cp, cq]⟩
  | mul _ _ ih jh =>
    obtain ⟨p,hp,dp,cp⟩ := ih
    obtain ⟨q,hq,dq,cq⟩ := jh
    exact ⟨p*q, fun z => by simp only [hp,hq,eval_mul], natDegree_mul_le.trans (Nat.add_le_add dp dq),
      by rw [coeff_mul_add_eq_of_natDegree_le dp dq, cp, cq]⟩

theorem Pencil.direction (h : Pencil n f F) (A : Matrix V V ℂ) :
    Pencil n (fun M => deriv (fun z : ℂ => f (M + z • A)) 0) (fun _ => 0) := by
  induction h with
  | const c => simp only [deriv_const']; exact .const _
  | lower n c => simp only [deriv_const']; exact .lower _ _
  | entry i j =>
    have he (M : Matrix V V ℂ) : deriv (fun z : ℂ => (M + z • A) i j) 0 = A i j := by
      simp
    simp_rw [he]
    exact .lower _ _
  | @add n f g F G hf hg ih jh =>
    have he (M : Matrix V V ℂ) := deriv_fun_add (hf.algebraic.diff M A) (hg.algebraic.diff M A)
    simp_rw [he]
    simpa only [add_zero] using ih.add jh
  | @mul m n f g F G hf hg ih jh =>
    have he (M : Matrix V V ℂ) := deriv_fun_mul (hf.algebraic.diff M A) (hg.algebraic.diff M A)
    simp_rw [he, zero_smul, add_zero]
    simpa only [zero_mul, mul_zero, add_zero] using (ih.mul hg).add (hf.mul jh)

theorem Pencil.apply_step (h : Pencil n f F) (A : Matrix V V ℂ) :
    Pencil n (step A f) F := by
  unfold step
  have hd := (Pencil.const (-1)).mul (h.direction A)
  rw [Nat.zero_add] at hd
  simpa only [neg_one_mul, sub_eq_add_neg, neg_zero, add_zero] using h.add hd

theorem Pencil.zero (n : ℕ) : Pencil (V := V) n (fun _ => 0) (fun _ => 0) := by
  cases n with
  | zero => exact .const _
  | succ n => exact .lower _ _

theorem pencil_sum {ι : Type} (s : Finset ι) (g : ι → Matrix V V ℂ → ℂ)
    (h : ∀ i, Pencil n (g i) (g i)) :
    Pencil n (fun M => ∑ i ∈ s, g i M) (fun A => ∑ i ∈ s, g i A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Pencil.zero _
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem pencil_prod (s : Finset V) (σ : Equiv.Perm V) :
    Pencil #s (fun M => ∏ i ∈ s, M (σ i) i) (fun A => ∏ i ∈ s, A (σ i) i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, card_empty]; exact .const _
  | insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    rw [Nat.add_comm]
    exact (Pencil.entry _ _).mul ih

variable [Fintype V] [DecidableEq V]

theorem mixed_pencil (l : List (Matrix V V ℂ)) :
    Pencil (Fintype.card V) (mixed l) Matrix.det := by
  induction l with
  | nil =>
    rw [mixed_nil, show (Matrix.det : Matrix V V ℂ → ℂ) =
        (fun M => ∑ σ, (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M (σ i) i)
        from funext Matrix.det_apply']
    apply pencil_sum
    intro σ
    simpa only [Nat.zero_add, card_univ] using
      (Pencil.const (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ)).mul (pencil_prod univ σ)
  | cons A l ih => exact ih.apply_step A

theorem mixed_degree (l : List (Matrix V V ℂ)) (M A : Matrix V V ℂ) (p : ℂ[X])
    (he : ∀ z : ℂ, mixed l (M + z • A) = p.eval z) :
    p.natDegree ≤ Fintype.card V ∧ p.coeff (Fintype.card V) = A.det := by
  obtain ⟨q, hq, hd, hc⟩ := (mixed_pencil l).slice M A
  have h : p = q := Polynomial.funext fun z => (he z).symm.trans (hq z)
  exact h.symm ▸ And.intro hd hc

end InterlacingAndEntropy.Mixed
