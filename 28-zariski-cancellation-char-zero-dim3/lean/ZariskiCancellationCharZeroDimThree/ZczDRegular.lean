import ZariskiCancellationCharZeroDimThree.ZczLFactors
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

def scalar (A : Type) [CommRing A] [Algebra k A] (t : kˣ) : A := algebraMap k A (t : k)

theorem scalar_eq (t : kˣ) (a : A) : scalar A t * a = (t : k) • a :=
  (Algebra.smul_def _ _).symm

theorem scalar_unit (A : Type) [CommRing A] [Algebra k A] (t : kˣ) : IsUnit (scalar A t) :=
  IsUnit.map (algebraMap k A) t.isUnit

theorem scalar_inverse (A : Type) [CommRing A] [Algebra k A] (t : kˣ) :
    scalar A t * scalar A t⁻¹ = 1 := by
  rw [scalar, scalar, ← map_mul, Units.mul_inv, map_one]

theorem scalar_one (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    scalar A (1 : kˣ) = 1 := map_one (algebraMap k A)

/-- A function on the punctured parameter line extends polynomially. -/
def Extends (f : kˣ → A) : Prop := ∃ p : Polynomial A, ∀ t, p.eval (scalar A t) = f t

theorem extends_const (a : A) : Extends (fun _ : kˣ => a) :=
  ⟨Polynomial.C a, fun _ => Polynomial.eval_C⟩

theorem extends_add {f g : kˣ → A} (hf : Extends f) (hg : Extends g) :
    Extends (fun t => f t + g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p+q, fun t => by rw [Polynomial.eval_add, hp, hq]⟩

theorem extends_mul {f g : kˣ → A} (hf : Extends f) (hg : Extends g) :
    Extends (fun t => f t * g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p*q, fun t => by rw [Polynomial.eval_mul, hp, hq]⟩

theorem scalar_ext [CharZero k] [IsDomain A] {p q : Polynomial A}
    (h : ∀ t : kˣ, p.eval (scalar A t) = q.eval (scalar A t)) : p = q := by
  let u : ℕ → kˣ := fun n => Units.mk0 (↑(n+1)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hi : Function.Injective (fun n => scalar A (u n)) := by
    intro n m he
    have hm : ((↑(n+1)) : k) = ↑(m+1) := (algebraMap k A).injective he
    exact Nat.succ.inj (Nat.cast_injective hm)
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hi)
  rintro _ ⟨n, rfl⟩
  exact h (u n)

/-- Pointwise regular family of derivations. -/
def Regular (F : kˣ → Derivation k A A) : Prop := ∀ a, Extends fun t => F t a

def limitValue {F : kˣ → Derivation k A A} (h : Regular F) (a : A) :=
  (Classical.choose (h a)).eval 0

theorem limitValue_eq [CharZero k] [IsDomain A] {F : kˣ → Derivation k A A}
    (h : Regular F) {a : A} {p : Polynomial A} (hp : ∀ t, p.eval (scalar A t) = F t a) :
    limitValue h a = p.eval 0 := by
  unfold limitValue
  rw [scalar_ext (p := Classical.choose (h a)) (q := p)
    (fun t => (Classical.choose_spec (h a) t).trans (hp t).symm)]

end ZariskiCancellationCharZeroDimThree.Danielewski
