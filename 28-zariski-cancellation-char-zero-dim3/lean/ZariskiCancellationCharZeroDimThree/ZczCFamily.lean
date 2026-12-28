import ZariskiCancellationCharZeroDimThree.ZczCRoundTrip
import ZariskiCancellationCharZeroDimThree.ZczCIndex
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

variable {n : ℕ}

def coefficient (a : Vars n → R) := (∏ i, tail a i)^3

def equation (a : Vars n → R) := H (pval a) (coefficient a) (row a)

def chart (a : Vars n → R) : (Vars n → R) × R :=
  let t := forward (pval a) (coefficient a) (row a)
  (pack (pval a) (tail a) t.1,t.2)

def recover (v : Vars n → R) (w : R) : Vars n → R :=
  pack (pval v) (tail v) (backward (pval v) (coefficient v) (row v) w)

@[simp] theorem pack_coef (a : Vars n → R) (v : Row R) :
    coefficient (pack (pval a) (tail a) v) = coefficient a := rfl

theorem chart_eq (a : Vars n → R) : equation (chart a).1 = 0 := by
  simp only [equation, chart, pack_p, pack_coef, pack_row, forward_eq]

theorem chart_free (a : Vars n → R) : recover (chart a).1 (chart a).2 = a := by
  simp only [recover, chart, pack_p, pack_coef, pack_tail, pack_row, free_roundtrip, unpack]

theorem chart_cyl (a : Vars n → R) (w : R) (h : equation a = 0) :
    chart (recover a w) = (a,w) := by
  simp only [recover, chart, pack_p, pack_coef, pack_tail, pack_row,
    cyl_roundtrip (pval a) (coefficient a) (row a) w h, unpack]

theorem chart_inj : Function.Injective (chart (R := R) (n := n)) := by
  intro a b he
  simpa only [chart_free] using congrArg (fun v => recover v.1 v.2) he

end ZariskiCancellationCharZeroDimThree.Stable
