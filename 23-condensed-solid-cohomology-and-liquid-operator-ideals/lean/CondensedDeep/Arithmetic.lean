import CondensedDeep.Fractions

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

def factorialBase (i : ℕ) := i + 2
lemma factorial_lower (i : ℕ) : 2 ≤ factorialBase i := Nat.le_add_left _ _

lemma place_factorial (i : ℕ) : place factorialBase i = (i+1).factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [place, ih, Nat.factorial_succ (i+1)]; rfl

lemma fraction_onto : Function.Surjective (fraction factorialBase) := by
  intro r
  obtain ⟨m,hm⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ r.den)
  refine ⟨Finsupp.single r.den (r.num * m), ?_⟩
  rw [fraction_single, place_factorial, hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have h : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    exact Nat.factorial_ne_zero _ hm
  rw [mul_div_mul_right _ _ (by exact_mod_cast h), Rat.num_div_den]

lemma character_onto : Function.Surjective (character factorialBase) :=
  (QuotientAddGroup.mk'_surjective _).comp fraction_onto

def rangeFull {F G : Type} [AddCommGroup F] [AddCommGroup G]
    (f : F →+ G) (h : Function.Surjective f) : f.range ≃+ G :=
  AddEquiv.ofBijective f.range.subtype
    ⟨fun _ _ e => Subtype.ext e, fun y => ⟨⟨y,h y⟩,rfl⟩⟩

abbrev ProfiniteIntegers := Completion factorialBase
abbrev AdelicQuotient := Circle factorialBase

def ext_profinite_integers :
    Ext.{0} ProfiniteIntegers (disc ℤ) 1 ≃+ RatModInt :=
  (ext_completion factorial_lower).trans (rangeFull _ character_onto)

def ext_adelic_quotient : Ext.{0} AdelicQuotient (disc ℤ) 1 ≃+ ℚ :=
  (ext_circle factorial_lower).trans (rangeFull _ fraction_onto)

abbrev Adic (p : ℕ) := Completion (fun _ => p)
abbrev Primary (p : ℕ) := (character (fun _ => p)).range

lemma place_power (p i : ℕ) : place (fun _ => p) i = p ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [place, ih, pow_succ']

theorem primary_iff {p : ℕ} (hp : 2 ≤ p) (r : RatModInt) :
    r ∈ Primary p ↔ ∃ (i : ℕ) (a : ℤ), (↑((a : ℚ) / (p : ℚ)^i) : RatModInt) = r := by
  rw [Primary, character_range (w := fun _ => p) (fun _ => hp)]
  simp_rw [place_power, Nat.cast_pow]

def ext_adic {p : ℕ} (hp : 2 ≤ p) : Ext.{0} (Adic p) (disc ℤ) 1 ≃+ Primary p :=
  ext_completion (fun _ => hp)

theorem ext_adic_ge_two {p : ℕ} (hp : 2 ≤ p) {M : LightCondAb} (hM : IsLightSolid M)
    (n : ℕ) : Subsingleton (Ext.{0} (Adic p) M (n+2)) :=
  presented_ext_high (radix_mono (w := fun _ => p) (fun _ => hp)) hM n

end CondensedDeep
