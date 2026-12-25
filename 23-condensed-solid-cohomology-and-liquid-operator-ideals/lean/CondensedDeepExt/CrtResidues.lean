import CondensedDeep.InverseLimit
import CondensedDeep.Arithmetic
import Mathlib.Data.ZMod.QuotientRing
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt.Crt
local notation "Fr" => LiquidNullSequence.Free
variable {T U : LightProfinite.{0}} {w : ℕ → ℕ}

/-- Reduction from a stage divisible by an arbitrary modulus, not just to
the previous stage. -/
def red {d m : ℕ} (h : d ∣ m) := ZMod.castHom h (ZMod d)

lemma red_comp {d m n : ℕ} (h : d ∣ m) (k : m ∣ n) (x : ZMod n) :
    red h (red k x) = red (h.trans k) x :=
  DFunLike.congr_fun (ZMod.castHom_comp h k) x

lemma red_self {m : ℕ} (x : ZMod m) : red (dvd_refl m) x = x := by
  rw [red, ZMod.castHom_self]
  rfl

lemma place_chain (w : ℕ → ℕ) (n : ℕ) : place w n ∣ place w (n+1) :=
  dvd_mul_left _ _

lemma place_mono (w : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : place w i ∣ place w j := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (place_chain w _)

lemma red_residue (f : Fr T ⟶ Completion w) {i j : ℕ} (h : i ≤ j) (t : T) :
    red (place_mono w h) (residues f j t) = residues f i t := by
  induction h with
  | refl => exact red_self _
  | @step j h ih =>
    rw [← red_comp (place_mono w h) (place_chain w j)]
    have e : red (place_chain w j) (residues f (j+1) t) = residues f j t :=
      residues_compatible f j t
    rw [e, ih]

lemma red_independent (f : Fr T ⟶ Completion w) {d i j : ℕ}
    (hi : d ∣ place w i) (hj : d ∣ place w j) (t : T) :
    red hi (residues f i t) = red hj (residues f j t) := by
  rw [← red_residue f (le_max_left i j) t, ← red_residue f (le_max_right i j) t,
    red_comp, red_comp]

lemma section_ext (hw : ∀ i, 2 ≤ w i) {f g : Fr T ⟶ Completion w}
    (h : ∀ i t, residues f i t = residues g i t) : f = g := by
  apply (completionSections hw T).injective
  exact Subtype.ext (show residues f = residues g from
    funext fun i => LocallyConstant.ext (h i))

lemma factorial_multiple {d : ℕ} (hd : 0 < d) : d ∣ place factorialBase d := by
  rw [place_factorial]
  exact Nat.dvd_factorial hd (Nat.le_succ d)

def global (f : Fr T ⟶ ProfiniteIntegers) {d : ℕ} (hd : 0 < d) : LocallyConstant T (ZMod d) :=
  (residues f d).map (red (factorial_multiple hd))

lemma global_at (f : Fr T ⟶ ProfiniteIntegers) {d i : ℕ} (hd : 0 < d)
    (hi : d ∣ place factorialBase i) (t : T) :
    global f hd t = red hi (residues f i t) :=
  red_independent f (factorial_multiple hd) hi t

lemma global_red (f : Fr T ⟶ ProfiniteIntegers) {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (h : d ∣ m) (t : T) :
    red h (global f hm t) = global f hd t := by
  rw [global_at f hm (factorial_multiple hm), red_comp,
    global_at f hd (h.trans (factorial_multiple hm))]

abbrev primeBase (p : Nat.Primes) := fun _ : ℕ => p.val

lemma prime_lower (p : Nat.Primes) (i : ℕ) : 2 ≤ primeBase p i := p.2.two_le

lemma power_at (p : Nat.Primes) (i : ℕ) : p.val ^ i ∣ place (primeBase p) i :=
  dvd_of_eq (place_power p.val i).symm

def localDigit (p : Nat.Primes) (f : Fr T ⟶ Adic p.val) (i : ℕ) :
    LocallyConstant T (ZMod (p.val ^ i)) :=
  (residues f i).map (red (power_at p i))

lemma localDigit_red (p : Nat.Primes) (f : Fr T ⟶ Adic p.val) {i j : ℕ} (h : i ≤ j) (t : T) :
    red (Nat.pow_dvd_pow p.val h) (localDigit p f j t) = localDigit p f i t := by
  change red _ (red (power_at p j) (residues f j t)) = red (power_at p i) (residues f i t)
  rw [red_comp]
  exact red_independent f _ _ t

lemma local_ext (p : Nat.Primes) {f g : Fr T ⟶ Adic p.val}
    (h : ∀ i t, localDigit p f i t = localDigit p g i t) : f = g := by
  apply section_ext (prime_lower p)
  intro i t
  have e := congrArg (red (show place (primeBase p) i ∣ p.val ^ i from
    dvd_of_eq (place_power p.val i))) (h i t)
  unfold localDigit at e
  simp only [LocallyConstant.map_apply, Function.comp_apply, red_comp, red_self] at e
  exact e

end CondensedDeepExt.Crt
