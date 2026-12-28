import ZariskiCancellationCharZeroDimThree.ZczEJets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {D : Derivation k A A}

theorem iterate_diff_add (p q : Polynomial A) (n : ℕ) :
    Polynomial.derivative^[n] (p+q) =
      Polynomial.derivative^[n] p + Polynomial.derivative^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]

theorem orbitJets_add {a b : A} {p q : Polynomial A} (hp : OrbitJets D a p)
    (hq : OrbitJets D b q) : OrbitJets D (a+b) (p+q) := by
  intro n
  rw [iterate_diff_add, Polynomial.eval_add, hp n, hq n, lnd_iterate_add]

theorem orbitJets_mul {a b : A} {p q : Polynomial A} (hp : OrbitJets D a p)
    (hq : OrbitJets D b q) : OrbitJets D (a*b) (p*q) := by
  intro n
  induction n generalizing a b p q with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Polynomial.eval_mul,
      orbitJets_at_zero hp, orbitJets_at_zero hq]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply D,
      Polynomial.derivative_mul, iterate_diff_add, Polynomial.eval_add,
      ih (orbitJets_diff hp) hq, ih hp (orbitJets_diff hq), D.leibniz, smul_eq_mul,
      smul_eq_mul, mul_comm b (D a), lnd_iterate_add, add_comm]

variable [CharZero k]

/-- Integrate by finite polynomial primitives, without embedding in a fraction field. -/
def orbitPolynomial (hD : IsLND D) (a : A) : Polynomial A :=
  Classical.choose (orbitJets_exists hD a)

theorem orbitPolynomial_jets (hD : IsLND D) (a : A) :
    OrbitJets D a (orbitPolynomial hD a) :=
  Classical.choose_spec (orbitJets_exists hD a)

theorem orbitPolynomial_const (hD : IsLND D) {a : A} (ha : D a = 0) :
    orbitPolynomial hD a = Polynomial.C a :=
  orbitJets_unique (orbitPolynomial_jets hD a) (orbitJets_const ha)

def integrateLND (hD : IsLND D) : A →ₐ[k] Polynomial A where
  toFun := orbitPolynomial hD
  map_one' := (orbitPolynomial_const hD D.map_one_eq_zero).trans (map_one _)
  map_zero' := (orbitPolynomial_const hD (map_zero D)).trans (map_zero _)
  map_add' a b := orbitJets_unique (orbitPolynomial_jets hD _)
    (orbitJets_add (orbitPolynomial_jets hD a) (orbitPolynomial_jets hD b))
  map_mul' a b := orbitJets_unique (orbitPolynomial_jets hD _)
    (orbitJets_mul (orbitPolynomial_jets hD a) (orbitPolynomial_jets hD b))
  commutes' c := orbitPolynomial_const hD (D.map_algebraMap c)

theorem integrated_initial (hD : IsLND D) (a : A) : (integrateLND hD a).eval 0 = a :=
  orbitJets_at_zero (orbitPolynomial_jets hD a)

theorem integrated_derivative (hD : IsLND D) (a : A) :
    Polynomial.derivative (integrateLND hD a) = integrateLND hD (D a) :=
  orbitJets_unique (orbitJets_diff (orbitPolynomial_jets hD a))
    (orbitPolynomial_jets hD (D a))

end ZariskiCancellationCharZeroDimThree
