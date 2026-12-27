import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdParity
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

abbrev Level := ℤ ×ₗ ℤ ×ₗ ℤ
abbrev IndexP := ℕ × ℕ × ℕ × Sheet

def wa : Level := toLex (2,toLex (1,0))
def wb : Level := toLex (2,toLex (0,1))
def wd : Level := toLex (5,toLex (0,0))
def epsP : Level := toLex (0,toLex (0,1))
def wx := wa+wa
def wy := wb+wb

def edgeWt : Sheet → Level
  | .e => 0
  | .a => wa
  | .b => wb
  | .c => wa+wb

def level (i : IndexP) : Level :=
  i.1 • wx + i.2.1 • wy + i.2.2.1 • wd + edgeWt i.2.2.2

theorem levelInj : Function.Injective level := by
  rintro ⟨i,j,k,s⟩ ⟨a,b,c,t⟩ h
  have ex := congrArg (fun x : Level => (ofLex x).1) h
  have ey := congrArg (fun x : Level => (ofLex (ofLex x).2).1) h
  have ez := congrArg (fun x : Level => (ofLex (ofLex x).2).2) h
  cases s <;> cases t <;>
    simp [level, wx, wy, wa, wb, wd, edgeWt, ofLex_add] at ex ey ez <;>
    first | (exfalso; omega) | (simp only [Prod.mk.injEq, and_true]; omega)

theorem epsLe {x y : Level} (h : x < y) : x+epsP ≤ y := by
  simp only [Prod.Lex.lt_iff, Prod.Lex.le_iff, epsP, ofLex_add, Prod.fst_add, Prod.snd_add,
    ofLex_toLex] at h ⊢
  omega

theorem epsPos : (0 : Level) < epsP := by decide

theorem levelX (i j k : ℕ) (s : Sheet) : level (i+1,j,k,s) = wx+level (i,j,k,s) := by
  simp only [level, add_smul, one_smul]; abel

theorem levelY (i j k : ℕ) (s : Sheet) : level (i,j+1,k,s) = wy+level (i,j,k,s) := by
  simp only [level, add_smul, one_smul]; abel

theorem levelD (i j k : ℕ) (s : Sheet) : level (i,j,k+1,s) = wd+level (i,j,k,s) := by
  simp only [level, add_smul, one_smul]; abel

end KaplanskyCharZeroAndTorsionFreeGroupRings
