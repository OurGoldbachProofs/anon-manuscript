import ExactOddAsymptotic.Averaging.CosetSpan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Reduction

open ExactOddAsymptotic.Averaging.CosetSpan
variable {R : Type*} [CommRing R]

/-- Minimal basis expansions of the five multiples, tested in a subspace. -/
def FiveSeeds (X Q : R) (b : Fin 5 → R) (lo d : ℕ) (P : R → Prop) : Prop :=
  ∀ (w : R) (r : ℕ), r < 5 →
    (∀ i : Fin 5, ∀ t : ℕ, lo + 5*t ≤ d + r → P (w*b i*X^(5*t))) →
    P (w*Q*X^r)

/-- Ordinary representatives of the first d residues and the modulus. -/
def Residues (X : R) (b : Fin 5 → R) (lo d : ℕ) (P : R → Prop) : Prop :=
  ∀ w : R, (∀ i : Fin 5, ∀ j : ℕ, lo+j ≤ d+4 → P (w*b i*X^j)) →
    ∀ r : ℕ, r < d → P (w*X^r)

def MonicReduction (X Q : R) (d : ℕ) (P : R → Prop) : Prop :=
  ∀ (w : R) (s : ℕ), P (w*Q*X^s) →
    (∀ k : ℕ, k < d+s → P (w*X^k)) → P (w*X^(d+s))

variable {X Q : R} {b : Fin 5 → R} {lo d : ℕ} {P : R → Prop}

theorem lift (h : FiveSeeds X Q b lo d P) : LiftTest X Q b lo d P := by
  intro w t _ inp k hk
  let r := k % 5
  let s := k / 5
  have he : k = 5*s + r := by unfold s r; omega
  have step : ∀ i : Fin 5, ∀ z : ℕ, lo + 5*z ≤ d+r →
      P (w*X^(5*s)*b i*X^(5*z)) := by
    intro i z hz
    rw [show w*X^(5*s)*b i*X^(5*z) = w*b i*X^(5*(s+z)) by
      rw [Nat.mul_add, pow_add]; ring]
    exact inp i (s+z) (by omega)
  have hl := h (w*X^(5*s)) r (by unfold r; omega) step
  rw [show w*Q*X^k = w*X^(5*s)*Q*X^r by
    conv => lhs; rw [he, pow_add]
    ring]
  exact hl

theorem fill (seed : FiveSeeds X Q b lo d P)
    (hr : Residues X b lo d P) (hm : MonicReduction X Q d P) :
    FillTest X b lo d P := by
  intro w t ht inp k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases small : k < d
    · exact hr w (fun i j hj => inp i j (by omega)) k small
    let s := k-d
    have eq : k = d+s := by unfold s; omega
    rw [eq]
    apply hm w s
    · exact lift seed w t ht (fun i j hj => inp i (5*j) hj) s (by omega)
    · exact fun i hi => ih i (by omega) (by omega)

theorem span (seed : FiveSeeds X Q b lo d P)
    (hr : Residues X b lo d P) (hm : MonicReduction X Q d P)
    (h : ℕ) (room : 2*d+4 ≤ 2*lo+20*h) (base : lo ≤ d)
    (input : ∀ i j k l : Fin 5, ∀ s : ℕ, s ≤ 4*h →
      P (b i * b j * b k * b l * X^(5*s))) :
    ∀ s : ℕ, s + d ≤ 4*lo+20*h → P (Q * X^s) :=
  fourFactors (lift seed) (fill seed hr hm) room base input

end ExactOddAsymptotic.Averaging.Reduction
