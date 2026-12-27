import SerreUniformity.DiscriminantSaving
import SerreUniformity.CertificateTransfer
import SerreUniformity.PolarizationCut
import SerreUniformity.InertiaOrders
import SerreUniformity.ModularExamples
import SerreUniformity.RadicalBudget
import SerreUniformity.SymplecticImages

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity

open InertiaOrders FibreBounds ShortWitness SymplecticImages

/-- Subgroup alternatives after the determinant has been separated. -/
structure ImageCases where
  specialLinear : Prop
  line : Prop
  splitPair : Prop
  nonsplitPair : Prop
  exceptional : Prop
  dickson : ¬specialLinear → line ∨ splitPair ∨ nonsplitPair ∨ exceptional

def CyclicBound (stable : ℕ → Prop) (b : ℕ) := ∀ n, stable n → n ≤ b

theorem quadraticDescent {c : ImageCases} {p b : ℕ} {stable : ℕ → Prop}
    (D : CyclicBound stable b)
    (fixed : c.line → stable p) (pairs : c.splitPair → stable p)
    (hp : b < p) : ¬ c.line ∧ ¬ c.splitPair :=
  ⟨fun h => (not_lt_of_ge (D p (fixed h))) hp,
   fun h => (not_lt_of_ge (D p (pairs h))) hp⟩

/-- Normalizer descent to an ordered pair, with a four-to-one graph count. -/
def GraphInput (p u : ℕ) (split : Bool) : Prop :=
  ∃ n : ℕ, (if split then p ≤ n+3 else p+1 ≤ n+2) ∧
    ∃ f : Fin n → Fin u × Fin 4, Function.Injective f

theorem graphCut {p u : ℕ} {split : Bool} (hg : GraphInput p u split) :
    p ≤ 4*u + (if split then 3 else 1) := by
  obtain ⟨n,hn,f,hf⟩ := hg
  have hh := countGraphs f hf (u := u) (le_of_eq (Fintype.card_fin u))
  rw [Fintype.card_fin] at hh
  cases split
  · exact nonsplitCount hn hh
  · exact splitCount hn hh

/-- The tags are indices in the common set of moduli points with
one extra value reserved for 2. -/
structure BorelFamily (p u : ℕ) where
  root : ℝ
  nonnegative : 0 ≤ root
  fourth : (p : ℝ) = root^4
  logDisc : ℝ
  quadratic : logDisc ≤ Real.log (4*p)
  split : ℕ → Prop
  size : ℕ → ℝ
  primes : ShortChebotarev size split logDisc 2
  tag : ℕ → Fin (u+1)
  skipTwo : ∀ a, a ≠ 2 → split a → size a < root → tag a ≠ tag 2
  minima : ∀ a b, a ≠ 2 → b ≠ 2 → split a → split b → size a < root →
    size b < root → tag a = tag b → a = b

theorem polarizationsOverflow {p u L : ℕ} (x : BorelFamily p u)
    (hL : Real.log (2*((u:ℝ)+1)) ≤ L) (hc : PolarizationCut.cutoff u L < p) :
    False :=
  PolarizationCut.shortMinima x.fourth x.nonnegative x.quadratic hL hc
    x.primes 2 x.tag x.skipTwo x.minima

def exceptionalInput (p d : ℕ) :=
  ∃ (i : InertialData p d) (k : Polyhedral), i.order ≤ maximumOrder k

def degreeCut (d b u : ℕ) := max b (max (4*u+3) (15*d+1))

theorem degreeUniform {p d L u : ℕ} (c : ImageCases)
    (hL : Real.log (2*((u:ℝ)+1)) ≤ L)
    (line : c.line → Nonempty (BorelFamily p u))
    (sp : c.splitPair → GraphInput p u true)
    (ns : c.nonsplitPair → GraphInput p u false)
    (ex : c.exceptional → exceptionalInput p d)
    (hp : degreeCut d (PolarizationCut.cutoff u L) u < p) : c.specialLinear := by
  unfold degreeCut at hp
  by_contra hn
  rcases c.dickson hn with h | h | h | h
  · obtain ⟨x⟩ := line h
    exact polarizationsOverflow x hL (by omega)
  · have h' : p ≤ 4*u+3 := graphCut (sp h)
    omega
  · have h' : p ≤ 4*u+1 := graphCut (ns h)
    omega
  · obtain ⟨i,k,hk⟩ := ex h
    have h' := exceptionalCeiling i k hk
    omega

/-- Height input parametrized by the three one-prime estimates.
x is at least the prime, or its square root in the isogeny case. -/
structure LogInput (p : ℕ) (a b c : ℝ) (power : ℕ) where
  x : ℝ
  positive : 0 < x
  level : (p:ℝ) ≤ x^power
  periods : x ≤ a*(c + b*Real.log x)

noncomputable def logCap (a b c t : ℝ) (n : ℕ) :=
  (a*t*(c+b*(Real.log t-1))/(t-a*b))^n

theorem periodsCut {p n : ℕ} {a b c t : ℝ} (w : LogInput p a b c n)
    (ha : 0 < a) (hb : 0 ≤ b) (ht : a*b < t) : (p:ℝ) ≤ logCap a b c t n := by
  have h := invertLog w.positive ha hb ht w.periods
  exact le_trans w.level (pow_le_pow_left₀ w.positive.le h n)

theorem mixedCut {p d : ℕ} {c : ImageCases} (cost : Cost) (B S N : ℝ)
    (line : c.line → (p:ℝ) ≤ B)
    (pairs : c.splitPair → (p:ℝ) ≤ S)
    (ns : c.nonsplitPair → (p:ℝ) ≤ N)
    (ex : c.exceptional → exceptionalInput p d)
    (outer : Prop) (traceBound : outer → (p:ℝ) ≤ traceLimit cost)
    (CartanCharacter : c.splitPair ∨ c.nonsplitPair → outer)
    (hn : ¬c.specialLinear) :
    (p:ℝ) ≤ max (15*(d:ℝ)+1) (max B (min (max S N) (traceLimit cost))) := by
  rcases c.dickson hn with h | h | h | h
  · exact le_max_of_le_right (le_max_of_le_left (line h))
  · exact le_max_of_le_right (le_max_of_le_right
      (le_min (le_max_of_le_left (pairs h)) (traceBound (CartanCharacter (.inl h)))))
  · exact le_max_of_le_right (le_max_of_le_right
      (le_min (le_max_of_le_right (ns h)) (traceBound (CartanCharacter (.inr h)))))
  · obtain ⟨i,k,hk⟩ := ex h
    apply le_max_of_le_left
    exact_mod_cast exceptionalCeiling i k hk

/-- Use the sharper real-place isogeny base after block elimination. -/
theorem realPlaceThreshold {g p base i : ℕ} (hg : 0 < g) (hp : 0 < p)
    (hi : i ≤ g) (w : ReturnMap p g i (base^(2*g^2))) : p ≤ base^(2*g) := by
  have hh := degreeObstruction hp hi w
  rw [show 2*g^2 = (2*g)*g by ring, pow_mul] at hh
  by_contra! ha
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_left ha hg.ne')

end SerreUniformity

#print axioms SerreUniformity.quadraticDescent
#print axioms SerreUniformity.graphCut
#print axioms SerreUniformity.polarizationsOverflow
#print axioms SerreUniformity.degreeUniform
#print axioms SerreUniformity.periodsCut
#print axioms SerreUniformity.mixedCut
#print axioms SerreUniformity.realPlaceThreshold
