import AlgebraicLifting.OddTensor.LiftBasics
import AlgebraicLifting.OddTensor.LiftExterior

/-! # Sufficient conditions for arbitrary alternating backgrounds

First-order comparison takes place over dual numbers. In odd dimension
the infinitesimal skew term moves from the alternating part to the symmetric
part for the even-row comparison. This avoids any diagonalization.
-/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

def sym (L : Square n (ZMod p)[X]) : Square n (ZMod p)[X] :=
  C ((2 : ZMod p)⁻¹) • (L + Lᵀ)

def skew (L : Square n (ZMod p)[X]) : Square n (ZMod p)[X] :=
  C ((2 : ZMod p)⁻¹) • (L - Lᵀ)

def IsSkew (K : Square n (ZMod p)[X]) : Prop := ∀ i j, K j i = -K i j

theorem sym_isSymm (L : Square n (ZMod p)[X]) : (sym L).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [sym, add_comm]

theorem skew_isSkew (L : Square n (ZMod p)[X]) : IsSkew (skew L) := by
  intro i j
  simp [skew, ← mul_neg]

theorem field_two_ne (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using CharP.cast_ne_zero_of_ne_of_prime (ZMod p) (p := p)
    Nat.prime_two (by omega)

theorem sym_add_skew (hp : 3 ≤ p) (L : Square n (ZMod p)[X]) : sym L + skew L = L := by
  ext i j
  simp only [sym, skew, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, Matrix.sub_apply]
  rw [← mul_add, show L i j + L j i + (L i j - L j i) = 2 * L i j by ring, ← mul_assoc,
    ← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (field_two_ne hp), map_one, one_mul]

def MinorCondition (H : Square n (ZMod p)[X]) : Prop :=
  ∀ i j k l, derivative (minor H i j k l) = 0

def wedge {R : Type} [CommRing R] (D : Square n R) (h : Fin n → R) (i j k : Fin n) :=
  D j k * h i + D k i * h j + D i j * h k

def WedgeCondition (H K : Square n (ZMod p)[X]) : Prop :=
  ∀ i j k l, wedge (K.map derivative) (H.col l) i j k = 0

open TrivSqZeroExt

/-- The first-order substitution X ↦ X + t ε. -/
def jet (t : (ZMod p)[X]) : (ZMod p)[X] →+* DualNumber (ZMod p)[X] where
  toFun f := ⟨f, t * derivative f⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change t * derivative (a + b) = t * derivative a + t * derivative b
      rw [derivative_add, mul_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change t * derivative (a * b) = a * (t * derivative b) + t * derivative a * b
      rw [derivative_mul]
      ring

theorem jet_fst (t f : (ZMod p)[X]) : (jet t f).fst = f := rfl

theorem jet_snd (t f : (ZMod p)[X]) : (jet t f).snd = t * derivative f := rfl

theorem jet_two (hp : 3 ≤ p) : IsUnit (2 : DualNumber (ZMod p)[X]) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (field_two_ne hp)).map
    ((jet 0).comp (C : ZMod p →+* (ZMod p)[X]))

theorem jet_minor (H M : Square n (ZMod p)[X])
    (hc : ∀ i j k l, H i k * derivative (M j l) + derivative (M i k) * H j l -
        (H i l * derivative (M j k) + derivative (M i l) * H j k) = 0)
    (i j k l : Fin n) :
    minor (M.map (jet 1) - (M - H).map (jet 0)) i j k l =
      minor (H.map (jet 0)) i j k l := by
  apply TrivSqZeroExt.ext
  · simp [minor, jet_fst]
  · simpa [minor, jet_snd, jet_fst] using hc i j k l

theorem directional_det (hp : 3 ≤ p) (H K : Square n (ZMod p)[X])
    (hH : H.IsSymm) (hK : IsSkew K)
    (hd : ∀ i j, derivative ((H + K) i j) = (-1) ^ n * derivative ((H + K) j i))
    (hc : ∀ i j k l, H i k * derivative ((H + K) j l) + derivative ((H + K) i k) * H j l -
        (H i l * derivative ((H + K) j k) + derivative ((H + K) i l) * H j k) = 0) :
    derivative (H + K).det = 0 := by
  let M := H + K
  let A := K.map (jet 0)
  let B := M.map (jet 1) - A
  have hbc : ∀ i j k l, minor B i j k l = minor (H.map (jet 0)) i j k l := by
    simpa only [B, A, M, add_sub_cancel_left] using jet_minor H (H + K) hc
  have hplus : B + A = M.map (jet 1) := sub_add_cancel _ _
  have hminus : -B + A = -(M.map (jet ((-1) ^ n)))ᵀ := by
    ext i j : 1
    apply TrivSqZeroExt.ext
    · simp [A, B, M, jet_fst, hH.apply i j, hK i j]
      ring
    · simpa only [A, B, M, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.map_apply,
        Matrix.transpose_apply, snd_neg, snd_add, snd_sub, jet_snd, zero_mul, one_mul, sub_zero,
        add_zero] using congrArg Neg.neg (hd i j)
  have hs : -H.map (jet 0) + A = (K - H).map (jet 0) := by
    ext i j : 1
    simp [A, sub_eq_neg_add]
  have e := det_even_part (jet_two hp) hbc A
  rw [hplus, hminus, det_neg, det_transpose, Fintype.card_fin, hs,
    show H.map (jet 0) + A = M.map (jet 0) from (Matrix.map_add _ (map_add _) H K).symm] at e
  have mapdet (N : Square n (ZMod p)[X]) (t : (ZMod p)[X]) :
      (N.map (jet t)).det = jet t N.det := ((jet t).map_det N).symm
  rw [mapdet, mapdet, mapdet, mapdet, ← map_neg (jet ((-1) ^ n)) 1 |>.trans
    (congrArg Neg.neg (map_one _))] at e
  have he := congrArg TrivSqZeroExt.snd e
  have sq : ((-1 : (ZMod p)[X]) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n, pow_mul, neg_one_sq, one_pow]
  simp only [← map_pow, ← map_mul, snd_add, jet_snd, derivative_mul, derivative_pow,
    derivative_neg, derivative_one, neg_zero, mul_zero, zero_mul, zero_add, add_zero, one_mul] at he
  rw [← mul_assoc, ← pow_two, sq, one_mul, ← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (two_ne hp)

theorem background_skew (K : Square n (ZMod p)[X]) (hK : IsSkew K)
    (A : Square n (ZMod p)) (hA : Alternating A) : IsSkew (A.map C + K) := by
  intro i j
  simp [hA i j, hK i j, add_comm]

theorem even_sufficient (hp : 3 ≤ p) (hn : Even n) (H K : Square n (ZMod p)[X])
    (hH : H.IsSymm) (hK : IsSkew K) (hk : Stationary K) (hh : MinorCondition H) :
    Universal Alternating (H + K) := by
  intro A ha
  rw [← add_assoc, add_comm (A.map C), add_assoc]
  apply directional_det hp _ _ hH (background_skew K hK A ha)
  · intro i j
    simp [hk i j, hk j i, hH.apply i j, hn.neg_one_pow]
  · intro i j k l
    simpa [minor, hk i k, hk j l, hk i l, hk j k, add_comm] using hh i j k l

theorem odd_sufficient (hp : 3 ≤ p) (hn : Odd n) (H K : Square n (ZMod p)[X])
    (hH : H.IsSymm) (hK : IsSkew K) (hh : Stationary H) (hk : WedgeCondition H K) :
    Universal Alternating (H + K) := by
  intro A ha
  rw [← add_assoc, add_comm (A.map C), add_assoc]
  apply directional_det hp _ _ hH (background_skew K hK A ha)
  · intro i j
    simp [hh i j, hh j i, hK i j, hn.neg_one_pow]
  · intro i j k l
    have e := hk i j l k
    have f := hk i j k l
    simp only [wedge, Matrix.col, Matrix.transpose_apply, Matrix.map_apply, hK i l, hK i k, derivative_neg,
      hH.apply k l] at e f
    simp only [Matrix.add_apply, Matrix.map_apply, derivative_add, derivative_C, hh i k, hh j l,
      hh i l, hh j k, zero_add]
    linear_combination e - f

end AlgebraicLifting.OddTensor.Lift
