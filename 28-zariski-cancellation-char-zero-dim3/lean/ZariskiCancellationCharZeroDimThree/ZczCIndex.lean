import ZariskiCancellationCharZeroDimThree.ZczCEquation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type}

abbrev Vars (n : ℕ) := Option (Option (Option (Option (Option (Fin n)))))

variable {n : ℕ}

def pval (a : Vars n → R) := a none

def tail (a : Vars n → R) (i : Fin n) := a (some (some (some (some (some i)))))

def row (a : Vars n → R) : Row R :=
  (a (some none),a (some (some none)),a (some (some (some none))),
    a (some (some (some (some none)))))

def pack (p : R) (t : Fin n → R) (v : Row R) : Vars n → R :=
  fun a => Option.elim a p (fun i => Option.elim i v.1 (fun j => Option.elim j v.2.1
    (fun l => Option.elim l v.2.2.1 (fun m => Option.elim m v.2.2.2 t))))

@[simp] theorem pack_p (p : R) (t : Fin n → R) (v : Row R) : pval (pack p t v) = p := rfl
@[simp] theorem pack_tail (p : R) (t : Fin n → R) (v : Row R) : tail (pack p t v) = t := rfl
@[simp] theorem pack_row (p : R) (t : Fin n → R) (v : Row R) : row (pack p t v) = v := rfl

@[simp] theorem unpack (a : Vars n → R) : pack (pval a) (tail a) (row a) = a := by
  funext i
  rcases i with _|(_|(_|(_|(_|i)))) <;> rfl

theorem vars_card (n : ℕ) : Fintype.card (Vars n) = n+1+4 := by
  simp [Vars]

end ZariskiCancellationCharZeroDimThree.Stable
