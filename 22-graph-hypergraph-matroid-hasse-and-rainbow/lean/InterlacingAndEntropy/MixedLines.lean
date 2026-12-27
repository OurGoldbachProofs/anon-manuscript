module
public import InterlacingAndEntropy.MixedDirections
public import InterlacingAndEntropy.SpectralPencil
public import InterlacingAndEntropy.MatchingBarrier
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Mixed

open Matrix Polynomial Matching
open scoped ComplexOrder ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V]
variable {l : List (Matrix V V ℂ)} {A M B : Matrix V V ℂ}

def Line (l : List (Matrix V V ℂ)) (M A : Matrix V V ℂ) (p : ℂ[X]) :=
  ∀ z : ℂ, mixed l (M + z • A) = A.det * p.eval z

theorem normalize (hl : ∀ X ∈ l, X.PosSemidef) (hm : M.IsHermitian) (ha : A.PosDef) :
    ∃ p : ℂ[X], Line l M A p ∧ p.Monic ∧ p.natDegree = Fintype.card V ∧ RealSplit p := by
  obtain ⟨q, he, hd, hq⟩ := (mixed_pencil l).slice M A
  have hn := ha.det_pos.ne'
  let p := C A.det⁻¹ * q
  have hp : Line l M A p := by
    intro z
    unfold p
    rw [he, eval_C_mul, mul_inv_cancel_left₀ hn]
  have hdeg : p.natDegree = Fintype.card V := by
    unfold p
    rw [natDegree_C_mul (inv_ne_zero hn)]
    exact natDegree_eq_of_le_of_coeff_ne_zero hd (hq.trans_ne hn)
  refine ⟨p, hp, ?_, hdeg, fun z hz => mixed_real_roots l hl ha hm z ?_⟩
  · rw [Monic.def, leadingCoeff, hdeg]
    unfold p
    rw [coeff_C_mul, hq, inv_mul_cancel₀ hn]
  · rw [hp, IsRoot.def.mp hz, mul_zero]

variable {p q : ℂ[X]}

theorem Line.value (hp : Line l M A p) (ha : A.PosDef) (z : ℂ) :
    (mixed l (M + z • A)).re = A.det.re * (p.eval z).re := by
  rw [hp, Complex.mul_re, ← (Complex.pos_iff.mp ha.det_pos).2, zero_mul, sub_zero]

theorem Line.initial (hp : Line l M A p) (ha : A.PosDef) :
    (mixed l M).re = A.det.re * (p.eval 0).re := by simpa using hp.value ha 0

theorem Line.slope (hp : Line l M A p) (ha : A.PosDef) (z : ℂ) :
    p.derivative.eval z / p.eval z =
    diff A (mixed l) (M + z • A) / mixed l (M + z • A) := by
  have e := diff_on_line M A (C A.det * p) (F := mixed l)
    (fun t => by rw [hp, eval_C_mul]) z
  rw [e, hp, derivative_C_mul, eval_C_mul, mul_div_mul_left _ _ ha.det_pos.ne']

theorem Line.slope_zero (hp : Line l M A p) (ha : A.PosDef) :
    p.derivative.eval 0 / p.eval 0 = diff A (mixed l) M / mixed l M := by
  simpa using hp.slope ha 0

theorem Line.compat (hp : Line l M A p) (hq : Line (B :: l) M A q)
    (ha : A.PosDef) (hm : M.IsHermitian) (hb : B.PosSemidef)
    (hl : ∀ X ∈ l, X.PosSemidef) : Compatible q p := by
  intro a b ha' _ hab z hz he
  have hc : ((a : ℂ) • B).PosSemidef := hb.smul (Complex.nonneg_iff.mpr ⟨ha', rfl⟩)
  apply mixed_ne ((a:ℂ) • B :: l) (List.forall_mem_cons.mpr ⟨hc, hl⟩) (above_line ha hm hz)
  have h := hq z
  rw [mixed_cons, step_eq] at h
  rw [mixed_cons, step_eq, diff_smul (mixed_algebraic l)]
  have ab : (a:ℂ) + b = 1 := by exact_mod_cast hab
  rw [hp] at h ⊢
  linear_combination (a:ℂ) * h + A.det * he - A.det * p.eval z * ab

def Clear (l : List (Matrix V V ℂ)) (M : Matrix V V ℂ) :=
  ∀ Y : Matrix V V ℂ, Y.PosSemidef → 0 < (mixed l (M + Y)).re

theorem Clear.start (hc : Clear l M) : 0 < (mixed l M).re := by
  simpa using hc 0 PosSemidef.zero

theorem Clear.left (hc : Clear l M) (hp : Line l M A p) (hr : RealSplit p)
    (ha : A.PosDef) : ∀ z : ℂ, p.IsRoot z → z.re < 0 := by
  intro z hz
  by_contra! h
  have h' := hc (z • A) (ha.posSemidef.smul (Complex.nonneg_iff.mpr ⟨h, (hr z hz).symm⟩))
  rw [hp, IsRoot.def.mp hz, mul_zero, Complex.zero_re] at h'
  exact lt_irrefl _ h'

end InterlacingAndEntropy.Mixed
