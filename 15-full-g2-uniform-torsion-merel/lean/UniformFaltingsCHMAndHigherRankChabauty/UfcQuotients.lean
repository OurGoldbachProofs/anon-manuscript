import UniformFaltingsCHMAndHigherRankChabauty.UfcModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial
noncomputable section

def cubic (a b c d : ℚ) : ℚ[X] :=
  C a * X^3 + C b * X^2 + C c * X + C d

def evenSix (a b c d : ℚ) : ℚ[X] := (cubic a b c d).comp (X^2)

theorem evenDegree {a b c d : ℚ} (ha : a ≠ 0) : (evenSix a b c d).natDegree = 6 := by
  have hh : (cubic a b c d).natDegree = 3 := by unfold cubic; compute_degree!
  rw [evenSix, natDegree_comp, hh, natDegree_X_pow]

theorem evenTop (a b c d : ℚ) : (evenSix a b c d).coeff 6 = a := by
  simp only [evenSix, cubic, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  compute_degree!

theorem smoothQuotient {a b c d : ℚ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hs : (cubic a b c d).Separable) : SmoothSix (evenSix a b c d) := by
  have h := evenDegree (b := b) (c := c) (d := d) ha
  refine ⟨h, discriminant (by rw [h]; decide) ?_⟩
  unfold evenSix Separable
  rw [derivative_comp]
  refine IsCoprime.mul_right ?_ (IsCoprime.map hs (compRingHom (X ^ 2)))
  apply (isCoprime_iff_aeval_ne_zero.{0} _ _).mpr
  intro A _ _ _ x
  by_cases hx : x = 0
  · left
    simp [cubic, hx, hd]
  · right
    simp [hx, one_add_one_eq_two]

abbrev EChart := Option (ℚ × ℚ)

def elliptic (f : ℚ[X]) : Set EChart := {p | match p with
  | none => True
  | some (t,y) => y^2 = f.eval t}

def first : Chart → EChart
  | (none,_) => none
  | (some x,y) => some (x^2,y)

def reciprocal : Chart → Chart
  | (none,y) => (some 0,y)
  | (some x,y) => if x = 0 then (none,y) else (some x⁻¹, y/x^3)

def second (P : Chart) := first (reciprocal P)

theorem inverseChart : Function.Involutive reciprocal := by
  rintro ⟨_|x,y⟩
  · simp [reciprocal]
  by_cases hx : x = 0
  · simp [reciprocal,hx]
  · simp [reciprocal,hx]

theorem secondMap (x y : ℚ) (h : x ≠ 0) :
    second (some x,y) = some (1/x^2,y/x^3) := by
  simp [second,reciprocal,h,first]

theorem specialMaps (y : ℚ) :
    first (none,y) = none ∧ second (none,y) = some (0,y) ∧
    first (some 0,y) = some (0,y) ∧ second (some 0,y) = none := by
  simp [first,second,reciprocal]

theorem reciprocalOn (a b c d : ℚ) (P : Chart) :
    On (evenSix a b c d) P ↔ On (evenSix d c b a) (reciprocal P) := by
  rcases P with ⟨_|x,y⟩
  · simp [On, evenTop, reciprocal]
    simp [evenSix, cubic]
  by_cases hx : x = 0
  · simp [On, reciprocal, hx, evenTop]
    simp [evenSix, cubic]
  · simp [On, evenSix, reciprocal, hx, cubic]
    field_simp
    constructor <;> intro h <;> linarith

theorem viaFirst (a b c d : ℚ) (P : Chart) :
    On (evenSix a b c d) P ↔ first P ∈ elliptic (cubic a b c d) ∧
      (P.1 = none → P.2^2 = a) := by
  rcases P with ⟨_|x,y⟩
  · simp [On, first, evenTop, elliptic]
  · simp [On, first, evenSix, elliptic]

theorem viaSecond (a b c d : ℚ) (P : Chart) :
    On (evenSix a b c d) P ↔ second P ∈ elliptic (cubic d c b a) ∧
      (P.1 = some 0 → P.2^2 = d) := by
  rw [reciprocalOn, viaFirst]
  rcases P with ⟨_|x,y⟩
  · simp [second,reciprocal]
  by_cases hx : x = 0 <;> simp [second,reciprocal,hx]

def signBit (P : Chart) : Bool :=
  match P.1 with
  | none => decide (0 ≤ P.2)
  | some x => decide (0 ≤ x)

theorem signedUnique {x y : ℚ} (h : x^2 = y^2)
    (hs : (0 ≤ x) ↔ (0 ≤ y)) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh|hh
  · exact hh
  · by_cases hx : 0 ≤ x
    · linarith [hs.mp hx]
    · linarith [mt hs.mpr hx]

theorem finiteFirst {a b c d : ℚ} (h : (elliptic (cubic a b c d)).Finite) :
    {P | On (evenSix a b c d) P}.Finite := by
  apply Set.Finite.of_injOn (f := fun P => (first P, signBit P)) _ _
    (h.prod (Set.finite_univ : (Set.univ : Set Bool).Finite))
  · exact fun P hp => ⟨((viaFirst a b c d P).mp hp).1, Set.mem_univ _⟩
  · rintro ⟨_|x,y⟩ hp ⟨_|z,w⟩ hq he <;> simp [first,signBit] at he
    · have h1 := ((viaFirst a b c d _).mp hp).2 rfl
      have h2 := ((viaFirst a b c d _).mp hq).2 rfl
      exact Prod.ext rfl (signedUnique (h1.trans h2.symm) he)
    · exact Prod.ext (congrArg some (signedUnique he.1.1 he.2)) he.1.2

theorem finiteSecond {a b c d : ℚ} (h : (elliptic (cubic d c b a)).Finite) :
    {P | On (evenSix a b c d) P}.Finite := by
  apply Set.Finite.of_injOn (f := reciprocal) _ inverseChart.injective.injOn (finiteFirst h)
  exact fun P hp => (reciprocalOn _ _ _ _ P).mp hp

end

end Ufc
