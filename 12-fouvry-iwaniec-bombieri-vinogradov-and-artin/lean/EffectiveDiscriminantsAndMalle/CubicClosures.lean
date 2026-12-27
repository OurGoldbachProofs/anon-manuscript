import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.CubicClosures

/-- Moved points in the natural degree-three action. -/
def cubicLoss (a b c : Fin 3) : ℕ :=
  (if a = 0 then 0 else 1) + (if b = 1 then 0 else 1) + (if c = 2 then 0 else 1)

/-- Moved points on the two orientations, using inversion parity. -/
def quadraticLoss (a b c : Fin 3) : ℕ :=
  let inv : ℕ := (if b < a then 1 else 0) + (if c < a then 1 else 0) +
    (if c < b then 1 else 0)
  2 * (inv % 2)

/-- Moved points in the regular action. -/
def sexticLoss (a b c : Fin 3) : ℕ :=
  if a = 0 ∧ b = 1 ∧ c = 2 then 0 else 6

theorem characterTable : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    sexticLoss a b c = quadraticLoss a b c + 2 * cubicLoss a b c := by
  decide +kernel

/-- Entries of the list are the elements of all lower ramification groups,
with multiplicity across levels. Divide by inertia order to get the conductor. -/
def mass (f : Fin 3 → Fin 3 → Fin 3 → ℕ) (L : List (Equiv.Perm (Fin 3))) : ℕ :=
  (L.map (fun g => f (g 0) (g 1) (g 2))).sum

theorem massIdentity (L : List (Equiv.Perm (Fin 3))) :
    mass sexticLoss L = mass quadraticLoss L + 2 * mass cubicLoss L := by
  induction L with
  | nil => simp [mass]
  | cons g L ih =>
    have h := characterTable (g 0) (g 1) (g 2)
      (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem localExponent {e v₂ v₃ v₆ : ℕ} (L : List (Equiv.Perm (Fin 3))) (he : 0 < e)
    (h₂ : mass quadraticLoss L = e * v₂)
    (h₃ : mass cubicLoss L = e * v₃)
    (h₆ : mass sexticLoss L = e * v₆) :
    v₆ = v₂ + 2 * v₃ := by
  apply Nat.mul_left_cancel he
  rw [← h₆, massIdentity, h₂, h₃]
  ring

/-- The only local inputs are the three permutation conductor formulas.
The sign is obtained separately from the infinite place. -/
theorem signedClosure (d K N : ℤ) (hd : d ≠ 0) (hk : K ≠ 0) (hn : N ≠ 0)
    (hs : N.sign = d.sign)
    (hf : ∀ p : ℕ, p.Prime → ∃ (L : List (Equiv.Perm (Fin 3))) (e : ℕ), 0 < e ∧
      mass quadraticLoss L = e * d.natAbs.factorization p ∧
      mass cubicLoss L = e * K.natAbs.factorization p ∧
      mass sexticLoss L = e * N.natAbs.factorization p) :
    N = d * K ^ 2 := by
  have hd' : d.natAbs ≠ 0 := by simpa
  have hk' : K.natAbs ≠ 0 := by simpa
  have hn' : N.natAbs ≠ 0 := by simpa
  have ha : N.natAbs = d.natAbs * K.natAbs ^ 2 := by
    apply Nat.eq_of_factorization_eq hn' (mul_ne_zero hd' (pow_ne_zero _ hk'))
    intro p
    by_cases hp : p.Prime
    · obtain ⟨L, e, he, h₂, h₃, h₆⟩ := hf p hp
      rw [Nat.factorization_mul hd' (pow_ne_zero _ hk'), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact localExponent L he h₂ h₃ h₆
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  calc
    N = N.sign * ↑N.natAbs := (Int.sign_mul_natAbs N).symm
    _ = d.sign * ↑d.natAbs * (↑K.natAbs : ℤ) ^ 2 := by
      rw [hs, ha, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    _ = d * K ^ 2 := by
      rw [Int.sign_mul_natAbs]
      rcases Int.natAbs_eq_iff.mp (rfl : K.natAbs = K.natAbs) with h | h <;>
        rw [h] <;> simp

def swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def cycle : Equiv.Perm (Fin 3) := swap * Equiv.swap 1 2

def twoGroup : List (Equiv.Perm (Fin 3)) := [1, swap]

def threeGroup : List (Equiv.Perm (Fin 3)) := [1, cycle, cycle * cycle]

def fullGroup : List (Equiv.Perm (Fin 3)) :=
  threeGroup ++ [swap, swap * cycle, swap * cycle * cycle]

def massTriple (L : List (Equiv.Perm (Fin 3))) : ℕ × ℕ × ℕ :=
  (mass quadraticLoss L, mass cubicLoss L, mass sexticLoss L)

theorem inertiaChecks :
    massTriple twoGroup = (2, 2, 6) ∧
    massTriple threeGroup = (0, 6, 12) ∧
    massTriple fullGroup = (6, 12, 30) ∧
    massTriple (fullGroup ++ threeGroup) = (6, 18, 42) := by
  decide +kernel

theorem wildLength (t : ℕ)
    (hc : mass cubicLoss fullGroup + t * mass cubicLoss threeGroup = 6 * 3) :
    t = 1 ∧ mass sexticLoss fullGroup + t * mass sexticLoss threeGroup = 6 * 7 := by
  have h₁ : mass cubicLoss fullGroup = 12 := by decide +kernel
  have h₂ : mass cubicLoss threeGroup = 6 := by decide +kernel
  have h₃ : mass sexticLoss fullGroup = 30 := by decide +kernel
  have h₄ : mass sexticLoss threeGroup = 12 := by decide +kernel
  rw [h₁, h₂] at hc
  rw [h₃, h₄]
  omega

def depressedDisc (a b : ℤ) : ℤ := -4 * a ^ 3 - 27 * b ^ 2

theorem signedExamples :
    depressedDisc (-1) (-1) = -23 ∧
    (-23) * depressedDisc (-1) (-1) ^ 2 = -12167 ∧
    depressedDisc 0 (-2) = (-3) * 6 ^ 2 ∧
    (-3) * depressedDisc 0 (-2) ^ 2 = -((2 : ℤ) ^ 4 * 3 ^ 7) ∧
    (-3) * depressedDisc 0 (-2) ^ 2 = -34992 ∧
    depressedDisc (-4) (-1) = 229 ∧
    229 * depressedDisc (-4) (-1) ^ 2 = 229 ^ 3 := by
  decide +kernel


def detThree (a b c d e f g h i : ℤ) : ℤ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Cubic power-basis trace determinant and norm of the discriminant
of the remaining quadratic factor. -/
theorem traceAndRelativeNorm (a b : ℤ) :
    detThree 3 0 (-2*a) 0 (-2*a) (-3*b) (-2*a) (-3*b) (2*a^2) = depressedDisc a b ∧
    detThree (-4*a) (3*b) 0 0 (-a) (3*b) (-3) 0 (-a) = depressedDisc a b := by
  unfold detThree depressedDisc
  constructor <;> ring

theorem wildValuations :
    Nat.factorization 108 2 = 2 ∧ Nat.factorization 108 3 = 3 ∧
    Nat.factorization 34992 2 = 4 ∧ Nat.factorization 34992 3 = 7 := by
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  have aux (m n : ℕ) :
      Nat.factorization (2 ^ m * 3 ^ n) 2 = m ∧ Nat.factorization (2 ^ m * 3 ^ n) 3 = n := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow]
    simp [h₂.factorization, h₃.factorization]
  exact ⟨(aux 2 3).1, (aux 2 3).2, (aux 4 7).1, (aux 4 7).2⟩

/-- Relative index of the product basis in the pure cubic example. -/
theorem indexCorrection :
    depressedDisc 0 (-2) ^ 2 * (-3 : ℤ) ^ 3 = 3 ^ 2 * (-34992 : ℤ) ∧
    (-34992 : ℤ) ≠ depressedDisc 0 (-2) ^ 3 ∧
    (-12167 : ℤ).natAbs ≠ (depressedDisc (-1) (-1)).natAbs ^ 2 := by
  decide +kernel

/-- If the quadratic discriminant itself exceeds the proposed constant,
the square estimate fails. All variables in this lemma are absolute values. -/
theorem squareFailure (C d K N : ℕ) (h : C < d) (hk : 0 < K) (hf : N = d * K ^ 2) :
    C * K ^ 2 < N := by
  rw [hf]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

/-- Conversely, when the cubic conductor is large, a uniform lower
bound by a constant multiple of the cube fails. -/
theorem cubeFailure (C d f K N : ℕ) (h : C < f ^ 2) (hd : 0 < d)
    (hk : K = d * f ^ 2) (hf : N = d * K ^ 2) :
    C * N < K ^ 3 := by
  have hK : 0 < K := by rw [hk]; exact Nat.mul_pos hd (lt_of_le_of_lt (Nat.zero_le C) h)
  calc
    C * N = d * C * K ^ 2 := by rw [hf]; ring
    _ < d * f ^ 2 * K ^ 2 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left h hd) (by positivity)
    _ = K ^ 3 := by rw [← hk]; ring

end EffectiveDiscriminantsAndMalle.CubicClosures

#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.characterTable
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.massIdentity
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.localExponent
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.signedClosure
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.inertiaChecks
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.wildLength
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.signedExamples
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.traceAndRelativeNorm
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.wildValuations
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.indexCorrection
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.squareFailure
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.cubeFailure
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.cubicLoss
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.quadraticLoss
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.sexticLoss
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.mass
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.swap
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.cycle
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.twoGroup
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.threeGroup
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.fullGroup
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.massTriple
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.depressedDisc
#print axioms EffectiveDiscriminantsAndMalle.CubicClosures.detThree
