import CaccettaHaggkvistFlagAlgebraSystems.ChcMarks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Four

abbrev Dist := Mark → Mark → Mark → Mark → Mark → Mark → ℤ

def sum3 (f : Mark → ℤ) : ℤ := f .blank + f .arrow + f .back

def weight (w : Dist) : ℤ :=
  sum3 fun a => sum3 fun b => sum3 fun c =>
  sum3 fun d => sum3 fun e => sum3 fun f => w a b c d e f

def symmetric (w : Dist) : Prop := ∀ a b c d e f,
  w a b c d e f = w (rev a) d e b c f ∧
  w a b c d e f = w b a c (rev d) f e ∧
  w a b c d e f = w a c b e d (rev f)

def supported (w : Dist) : Prop := ∀ a b c d e f,
  0 ≤ w a b c d e f ∧ (0 < w a b c d e f ↔ valid a b c d e f = true)

def regularity (w : Dist) (p q : ℤ) (a b d : Mark) : ℤ :=
  sum3 fun c => sum3 fun e => sum3 fun f =>
  w a b c d e f * ((if c = .arrow then q else 0) - p)

def induction3 (w : Dist) (p q : ℤ) (d : Mark) : ℤ :=
  sum3 fun c => sum3 fun e => sum3 fun f =>
  w .back .back c d e f *
    ((if c ≠ .back ∧ e ≠ .back ∧ f ≠ .back then q else 0) - p -
     (if c = .arrow ∧ e = .arrow ∧ f = .arrow then q - p else 0))

def edgeMoment (w : Dist) (g : Mark → Mark → Mark → Mark → Mark → ℤ) : ℤ :=
  sum3 fun b => sum3 fun c => sum3 fun d => sum3 fun e => sum3 fun f =>
    w .arrow b c d e f * g b c d e f

def edgeMass (w : Dist) : ℤ := edgeMoment w fun _ _ _ _ _ => 1

def edgeSurplus (w : Dist) (p q : ℤ) : ℤ :=
  edgeMoment w fun _ c _ e _ =>
    (if c ≠ .back ∧ e ≠ .back then q else 0) -
    (if c = .arrow ∧ e = .arrow then q else 0) - p

def edgeGap (w : Dist) : ℤ :=
  edgeMoment w fun b c d e f =>
    if b = .arrow ∧ c = .arrow ∧ d = .arrow ∧ e = .arrow ∧ f = .blank then 1 else 0

abbrev Block := Mark → Mark → Mark → Mark → ℤ
abbrev Vector := Mark → Mark → ℤ

def block (w : Dist) (a : Mark) : Block :=
  fun b d c e => sum3 fun f => w a b c d e f

def quadratic (K : Block) (v : Vector) : ℤ :=
  sum3 fun b => sum3 fun d => sum3 fun c => sum3 fun e =>
    K b d c e * v b d * v c e

/-- Integer tests suffice for rational factors by clearing a common denominator. -/
def Feasible (w : Dist) (p q n : ℤ) : Prop :=
  0 < n ∧ weight w = n ∧ supported w ∧ symmetric w ∧
  (∀ a b d, regularity w p q a b d = 0) ∧
  (∀ d, 0 ≤ induction3 w p q d) ∧
  (∀ a, 0 ≤ edgeGap w * q ^ 2 + 2 * a * edgeSurplus w p q + a ^ 2 * edgeMass w) ∧
  (∀ v, 0 ≤ quadratic (block w .arrow) v) ∧
  (∀ v, 0 ≤ quadratic (block w .blank) v)

instance markForall (p : Mark → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (p .blank ∧ p .arrow ∧ p .back)
    ⟨fun h a => by cases a; exacts [h.1,h.2.1,h.2.2],fun h => ⟨h _,h _,h _⟩⟩

end Four

end Chc
