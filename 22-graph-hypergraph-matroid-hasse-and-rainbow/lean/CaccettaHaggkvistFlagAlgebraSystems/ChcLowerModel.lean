import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerData
import CaccettaHaggkvistFlagAlgebraSystems.ChcLDL

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

/-! The five-vertex test system uses a nonnegative degree multiplier,
three- and four-root induction with a sink, and six three-root blocks.
The symbols a through j correspond to pairs 01,02,03,04,12,13,14,23,24,34. -/

def allowed (a b c d e f g h i j : Mark) : Bool :=
  valid a b c e f h && !(cyclic a d g || cyclic b d i || cyclic c d j ||
    cyclic e g i || cyclic f g j || cyclic h i j)

abbrev supportedAt (w : Dist) (a b e : Mark) : Prop :=
  ∀ c d f g h i j, 0 ≤ w a b c d e f g h i j ∧
    (0 < w a b c d e f g h i j ↔ allowed a b c d e f g h i j = true)

abbrev symmetricAt (w : Dist) (a b e : Mark) : Prop :=
  ∀ c d f g h i j,
    w a b c d e f g h i j = w (rev a) e f g b c d h i j ∧
    w a b c d e f g h i j = w b a c d (rev e) h i f g j ∧
    w a b c d e f g h i j = w a c b d f e g (rev h) j i ∧
    w a b c d e f g h i j = w a b d c e g f i h (rev j)

def marginal (w : Dist) (a b e : Mark) : ℤ :=
  Four.sum3 fun c => Four.sum3 fun f => Four.sum3 fun h =>
  Four.sum3 fun d => Four.sum3 fun g => Four.sum3 fun i => Four.sum3 fun j =>
  w a b c d e f g h i j

def mass (w : Dist) : ℤ :=
  Four.sum3 fun a => Four.sum3 fun b => Four.sum3 fun e => marginal w a b e

def test (w : Dist) (a b e c f h : Mark) (z : Mark → Mark → Mark → Mark → ℤ) : ℤ :=
  Four.sum3 fun d => Four.sum3 fun g => Four.sum3 fun i => Four.sum3 fun j =>
  w a b c d e f g h i j * z d g i j

def degree (p q : ℤ) (d _ _ _ : Mark) : ℤ := (if d = .arrow then q else 0) - p

def supply (p q : ℤ) (d g i j : Mark) : ℤ :=
  (if d ≠ .back ∧ g ≠ .back ∧ i ≠ .back ∧ j ≠ .back then q else 0) - p -
    (if d = .arrow ∧ g = .arrow ∧ i = .arrow ∧ j = .arrow then q - p else 0)

abbrev degreeAt (w : Dist) (p q : ℤ) (a b e : Mark) : Prop :=
  ∀ c f h, 0 ≤ test w a b e c f h (degree p q)

abbrev induction3 (w : Dist) (p q : ℤ) : Prop :=
  ∀ e c f h, 0 ≤ test w .back .back e c f h (fun d g i _ => supply p q d g i i)

abbrev induction4 (w : Dist) (p q : ℤ) : Prop :=
  ∀ e f h, 0 ≤ test w .back .back e .back f h (supply p q)

abbrev Vector := Mark → Mark → Mark → ℤ
abbrev Block := Mark → Mark → Mark → Mark → Mark → Mark → ℤ

def block (w : Dist) (a b e : Mark) : Block :=
  fun c f h d g i => Four.sum3 fun j => w a b c d e f g h i j

def quadratic (K : Block) (v : Vector) : ℤ :=
  Four.sum3 fun c => Four.sum3 fun f => Four.sum3 fun h =>
  Four.sum3 fun d => Four.sum3 fun g => Four.sum3 fun i =>
  K c f h d g i * v c f h * v d g i

def PSD (w : Dist) (a b e : Mark) : Prop := ∀ v, 0 ≤ quadratic (block w a b e) v

def Feasible (w : Dist) (p q n : ℤ) : Prop :=
  0 < n ∧ mass w = n ∧
  (∀ a b e, supportedAt w a b e) ∧ (∀ a b e, symmetricAt w a b e) ∧
  (∀ a b e, degreeAt w p q a b e) ∧ induction3 w p q ∧ induction4 w p q ∧
  PSD w .blank .blank .blank ∧ PSD w .blank .blank .arrow ∧
  PSD w .blank .arrow .arrow ∧ PSD w .blank .arrow .back ∧
  PSD w .blank .back .back ∧ PSD w .arrow .arrow .arrow

end Chc.Lower
