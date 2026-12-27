module
public import InterlacingAndEntropy.StabilityCone
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Mixed

open Matrix Polynomial
open scoped ComplexOrder ComplexConjugate
variable {V : Type} {F G : Matrix V V ℂ → ℂ}

def diff (A : Matrix V V ℂ) (F : Matrix V V ℂ → ℂ) (M : Matrix V V ℂ) :=
  deriv (fun z : ℂ => F (M + z • A)) 0

theorem Algebraic.d (h : Algebraic F) (A : Matrix V V ℂ) : Algebraic (Mixed.diff A F) :=
  h.direction A

theorem diff_mul (A M : Matrix V V ℂ) (h : Algebraic F) (k : Algebraic G) :
    diff A (fun X => F X * G X) M = diff A F M * G M + F M * diff A G M := by
  simpa only [diff, zero_smul, add_zero] using deriv_fun_mul (h.diff M A) (k.diff M A)

theorem diff_add (A M : Matrix V V ℂ) (h : Algebraic F) (k : Algebraic G) :
    diff A (fun X => F X + G X) M = diff A F M + diff A G M :=
  deriv_fun_add (h.diff M A) (k.diff M A)

theorem diff_comm (h : Algebraic F) (A B M : Matrix V V ℂ) :
    diff A (diff B F) M = diff B (diff A F) M := by
  induction h with
  | const c => simp [diff]
  | entry i j => simp [diff]
  | @add f g hf hg ih jh =>
    rw [show diff B (fun X => f X + g X) = _ from funext fun X => diff_add B X hf hg,
      show diff A (fun X => f X + g X) = _ from funext fun X => diff_add A X hf hg,
      diff_add _ _ (hf.d _) (hg.d _), diff_add _ _ (hf.d _) (hg.d _), ih, jh]
  | @mul f g hf hg ih jh =>
    rw [show diff B (fun X => f X * g X) = _ from funext fun X => diff_mul B X hf hg,
      show diff A (fun X => f X * g X) = _ from funext fun X => diff_mul A X hf hg,
      diff_add _ _ ((hf.d _).mul hg) (hf.mul (hg.d _)),
      diff_add _ _ ((hf.d _).mul hg) (hf.mul (hg.d _)),
      diff_mul _ _ (hf.d _) hg, diff_mul _ _ hf (hg.d _),
      diff_mul _ _ (hf.d _) hg, diff_mul _ _ hf (hg.d _), ih, jh]
    ring

theorem diff_linear (h : Algebraic F) (A B M : Matrix V V ℂ) (z : ℂ) :
    diff (A + z • B) F M = diff A F M + z * diff B F M := by
  induction h with
  | const c => simp [diff]
  | entry i j => simp [diff]
  | add hf hg ih jh =>
    simp only [diff_add _ _ hf hg, ih, jh]
    ring
  | mul hf hg ih jh =>
    simp only [diff_mul _ _ hf hg, ih, jh]
    ring

theorem diff_smul (h : Algebraic F) (A M : Matrix V V ℂ) (z : ℂ) :
    diff (z • A) F M = z * diff A F M := by
  simpa [diff] using diff_linear h 0 A M z

theorem step_eq (A M : Matrix V V ℂ) (F : Matrix V V ℂ → ℂ) :
    step A F M = F M - diff A F M := rfl

theorem step_comm (h : Algebraic F) (A B M : Matrix V V ℂ) :
    step A (step B F) M = step B (step A F) M := by
  have e (U T : Matrix V V ℂ) :
      step U (step T F) M = F M - diff T F M - (diff U F M - diff U (diff T F) M) := by
    have he := deriv_fun_sub (h.diff M U) ((h.d T).diff M U)
    exact congrArg (fun x => F M - diff T F M - x) he
  rw [e, e, diff_comm h A B]
  ring

theorem diff_on_line (M A : Matrix V V ℂ) (p : ℂ[X])
    (he : ∀ z : ℂ, F (M + z • A) = p.eval z) (x : ℂ) :
    diff A F (M + x • A) = p.derivative.eval x := by
  have h (z : ℂ) : F (M + x • A + z • A) = p.eval (x + z) := by
    rw [add_assoc, ← add_smul, he]
  unfold diff
  rw [funext h]
  simpa [Function.comp_def] using (((p.hasDerivAt (x + 0)).comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add x)).deriv)

variable [Fintype V] [DecidableEq V]

theorem reflect (l : List (Matrix V V ℂ)) (hl : ∀ A ∈ l, A.PosSemidef) (M : Matrix V V ℂ) :
    mixed l Mᴴ = conj (mixed l M) := by
  induction l generalizing M with
  | nil => rw [mixed_nil, det_conjTranspose]; rfl
  | cons A l ih =>
    have hm := ih (fun B h => hl _ (List.mem_cons_of_mem _ h))
    have ha := (hl A List.mem_cons_self).isHermitian.eq
    obtain ⟨p,hp⟩ := (mixed_algebraic l).slice M A
    have he (z : ℂ) : mixed l (Mᴴ + z • A) = (p.map (starRingEnd ℂ)).eval z := by
      have h := hm (M + conj z • A)
      rw [conjTranspose_add, conjTranspose_smul, ha, hp] at h
      have eq := eval_map_apply (p := p) (starRingEnd ℂ) (conj z)
      simpa using h.trans eq.symm
    rw [mixed_cons, step, step, hm, funext he, funext hp, Polynomial.deriv, Polynomial.deriv,
      derivative_map, map_sub]
    simp

omit [DecidableEq V] in
theorem above_line {A M : Matrix V V ℂ} (ha : A.PosDef) (hm : M.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) : Above (M + z • A) := by
  intro x hx
  have he := Matrix.star_dotProduct x (M *ᵥ x)
  rw [star_mulVec, hm.eq, ← dotProduct_mulVec] at he
  have hzero : (star x ⬝ᵥ M *ᵥ x).im = 0 := by
    have h := congrArg Complex.im he
    simp at h
    linarith
  obtain ⟨hr,hi⟩ := Complex.pos_iff.mp (ha.dotProduct_mulVec_pos hx)
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_im, Complex.mul_im, ← hi, mul_zero, zero_add, hzero, zero_add]
  exact mul_pos hz hr

theorem mixed_real_roots (l : List (Matrix V V ℂ)) (hl : ∀ A ∈ l, A.PosSemidef)
    {A M : Matrix V V ℂ} (ha : A.PosDef) (hm : M.IsHermitian) (z : ℂ)
    (h : mixed l (M + z • A) = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · have e := reflect l hl (M + z • A)
    rw [h, map_zero, conjTranspose_add, conjTranspose_smul, hm.eq, ha.isHermitian.eq] at e
    exact False.elim (mixed_ne l hl (above_line ha hm (z := conj z) (by simpa)) e)
  · exact he
  · exact False.elim (mixed_ne l hl (above_line ha hm hp) h)

end InterlacingAndEntropy.Mixed
