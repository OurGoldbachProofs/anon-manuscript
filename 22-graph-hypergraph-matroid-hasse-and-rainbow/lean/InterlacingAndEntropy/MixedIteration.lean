module
public import InterlacingAndEntropy.MixedShift
public import InterlacingAndEntropy.SpectralJacobi

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Mixed

open Matrix Polynomial
open scoped ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]

def base (l : List (Matrix V V ℂ)) (u t : ℝ) :=
  (u:ℂ) • (1 : Matrix V V ℂ) + (t:ℂ) • l.sum

theorem iterate (l : List (Matrix V V ℂ)) {u t c : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hc : 0 < c) (hs : c < 1) (hd : 1 / t + c ≤ 1)
    (hl : ∀ A ∈ l, A.PosDef) (hb : ∀ A ∈ l, A.trace.re < c * u) :
    (base l u t).IsHermitian ∧ Clear l (base l u t) ∧
    (1 - c)^l.length * u^(Fintype.card V) ≤ (mixed l (base l u t)).re ∧
    ∀ B : Matrix V V ℂ, B.PosSemidef → B.trace.re < c * u → phi l (base l u t) B < c := by
  induction l with
  | nil =>
    have h : (base ([] : List (Matrix V V ℂ)) u t).PosDef := by
      simp only [base, List.sum_nil, smul_zero, add_zero]
      exact scale_pd PosDef.one hu
    have hh : Clear ([] : List (Matrix V V ℂ)) (base [] u t) :=
      fun _ hy => (Complex.pos_iff.mp (h.add_posSemidef hy).det_pos).1
    refine ⟨h.isHermitian, hh, ?_, fun B _ hB => ?_⟩
    · simp [base, mixed_nil]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    · rw [← scaled_iff (by simp) h.isHermitian hh.start hc]
      simp only [mixed_cons, mixed_nil, base, List.sum_nil, smul_zero, add_zero]
      apply scalar_step _ hu
      rw [trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inv_mul_lt_iff₀ hc]
      exact hB
  | cons A l ih =>
    rw [List.forall_mem_cons] at hl hb
    obtain ⟨hm,hcl,hg,hphi⟩ := ih hl.2 hb.2
    have hp : ∀ X ∈ l, X.PosSemidef := fun X hx => (hl.2 X hx).posSemidef
    have ha := hphi A hl.1.posSemidef hb.1
    have eq : base (A :: l) u t = base l u t + (t:ℂ) • A := by
      rw [base, base, List.sum_cons, smul_add, add_comm ((t:ℂ) • A), add_assoc]
    rw [eq]
    refine ⟨hm.add (scale_pd hl.1 ht).isHermitian,
      hcl.advance hp hm hl.1 (ha.trans hs) ht, ?_, fun B hB htrace =>
        hcl.transfer hp hm hl.1 hB ht hc hs hd ha (hphi B hB htrace)⟩
    rw [List.length_cons, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hs.le)).trans
      (hcl.gain hp hm hl.1 ht hc hs ha)

def bump (s : ℝ) (A : Matrix V V ℂ) := A + (s:ℂ) • (1 : Matrix V V ℂ)

variable {F : Matrix V V ℂ → ℂ}

omit [Fintype V] [DecidableEq V] in
theorem fold_alg (l : List (Matrix V V ℂ)) (h : Algebraic F) :
    Algebraic (l.foldr step F) := by
  induction l with
  | nil => exact h
  | cons A _ ih => exact ih.apply_step A

omit [Fintype V] [DecidableEq V] in
theorem commute (l : List (Matrix V V ℂ)) (h : Algebraic F) (A : Matrix V V ℂ) :
    step A (l.foldr step F) = l.foldr step (step A F) := by
  induction l with
  | nil => rfl
  | cons B l ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    exact funext (step_comm (fold_alg l h) A B)

omit [Fintype V] in
theorem fold_cont (l : List (Matrix V V ℂ)) (M : Matrix V V ℂ) (hf : Algebraic F) :
    Continuous fun s : ℝ => (l.map (bump s)).foldr step F M := by
  induction l generalizing F with
  | nil => exact continuous_const
  | cons B l ih =>
    let P (s : ℝ) := (l.map (bump s)).foldr step F
    have he (s : ℝ) : ((B :: l).map (bump s)).foldr step F M =
        (l.map (bump s)).foldr step (step B F) M +
        (s:ℂ) * ((l.map (bump s)).foldr step (step 1 F) M - P s M) := by
      rw [List.map_cons, List.foldr_cons, ← commute _ hf B, ← commute _ hf 1,
        bump, step_eq, diff_linear (fold_alg _ hf), step_eq, step_eq]
      unfold P
      ring
    simp_rw [he]
    exact (ih (hf.apply_step B)).add (Complex.continuous_ofReal.mul
      ((ih (hf.apply_step 1)).sub (ih hf)))

omit [Fintype V] in
theorem sum_bump (l : List (Matrix V V ℂ)) (s : ℝ) :
    (l.map (bump s)).sum = l.sum + ((l.length : ℂ)*s) • (1 : Matrix V V ℂ) := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul, bump]
    abel

end InterlacingAndEntropy.Mixed
