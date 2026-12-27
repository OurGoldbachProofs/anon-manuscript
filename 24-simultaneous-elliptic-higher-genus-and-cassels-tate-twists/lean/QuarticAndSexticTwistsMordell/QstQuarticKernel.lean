module

public import QuarticAndSexticTwistsMordell.QstInterfaces
public import QuarticAndSexticTwistsMordell.QstQuarticGroups
public import QuarticAndSexticTwistsMordell.QstQuarticHom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

open Polynomial

/-- A reduced rational expression for the map induced on the x-line. -/
theorem qDegreeTwo {D s : ℚ} (hD : D ≠ 0) (hs : s ≠ 0) :
    ∃ p q : ℚ[X], IsCoprime p q ∧ max p.natDegree q.natDegree = 2 ∧
      ∀ x : ℚ, q.eval x = x ∧ qX D s x = p.eval x / q.eval x := by
  refine ⟨C (s ^ 2) * (X ^ 2 - C D), X, ?_, ?_, ?_⟩
  · refine ⟨C (-(D * s ^ 2)⁻¹), C D⁻¹ * X, ?_⟩
    have h1 : C (-(D * s ^ 2)⁻¹) * C (s ^ 2) = -C D⁻¹ := by
      rw [← map_mul, ← map_neg]
      congr 1
      field_simp
    have h2 : C D⁻¹ * C D = (1 : ℚ[X]) := by rw [← map_mul, inv_mul_cancel₀ hD, map_one]
    rw [← mul_assoc, h1]
    linear_combination h2
  · rw [natDegree_C_mul (pow_ne_zero _ hs), natDegree_X_pow_sub_C, natDegree_X]
    decide
  · intro x
    simp [qX, mul_div_assoc]

lemma qPrimeCriterion {D : ℤ} : qFourthFree D ↔ PowerFree 4 D := by
  constructor
  · intro hf
    refine ⟨fun h => qParamNe hf (by rw [h]; simp), fun p hp hd => ?_⟩
    have h := Int.isUnit_iff.mp (hf p hd)
    have h2 := hp.two_le
    omega
  · rintro ⟨_, h⟩ a ha
    by_contra hu
    have he : a.natAbs ≠ 1 := by
      intro h1
      exact hu (Int.isUnit_iff.mpr (by simpa using Int.natAbs_eq_iff.mp h1))
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    have hd' : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hd
    exact h p hp ((pow_dvd_pow_of_dvd hd' 4).trans ha)

lemma qKilledKernel {D : ℤ} (hd : (D : ℚ) ≠ 0) (hn : ¬ IsSquare D) :
    killed 2 (qCurve D).Point = (qPhiHom hd).ker := by
  apply AddSubgroup.ext
  intro P
  change 2 • P = 0 ↔ qPhi hd P = 0
  constructor
  · intro hP
    cases P with
    | zero => rfl
    | some x y h =>
      have hy : y = 0 := by
        by_contra hy'
        obtain ⟨h', he⟩ := qDouble h hy'
        exact Point.some_ne_zero h' (he.symm.trans hP)
      have he := qEquation h
      rw [hy, zero_pow (by decide), eq_comm, mul_eq_zero, sub_eq_zero] at he
      rcases he with hx | hx
      · rw [qPhi, qMap, dite_eq_left hx]
      · exact (hn (Rat.isSquare_intCast_iff.mp ⟨x, hx.symm.trans (sq _)⟩)).elim
  · intro hP
    rw [← qDual_phi hd, hP]
    rfl

theorem qNonsquareTwo {D : ℤ} (hd : (D : ℚ) ≠ 0) (hn : ¬ IsSquare D) :
    Nonempty (killed 2 (qCurve D).Point ≃+ ZMod 2) := by
  rw [qKilledKernel hd hn]
  let h₀ : (qCurve D).Nonsingular 0 0 := qSmooth hd (by simp)
  let A := Point.some 0 0 h₀
  have hk (P) : P ∈ (qPhiHom hd).ker ↔ P = 0 ∨ P = A :=
    qMapKernel (s := 1) (by simp [hd] : -4 * (D : ℚ) ≠ 0) (by ring) h₀ P
  let f : ZMod 2 →+ (qCurve D).Point := qLift A (qDoubleZero h₀ rfl)
  have e1 : f 1 = A := one_nsmul _
  have hc : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  have hmem (g : ZMod 2) : f g ∈ (qPhiHom hd).ker := by
    rw [hk]
    rcases hc g with rfl | rfl
    · exact Or.inl (map_zero f)
    · exact Or.inr e1
  refine ⟨(AddEquiv.ofBijective (f.codRestrict _ hmem) ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro g hg
    rcases hc g with rfl | rfl
    · rfl
    · exact (Point.some_ne_zero h₀ (e1.symm.trans (congrArg Subtype.val hg))).elim
  · rintro ⟨P, hP⟩
    rcases (hk P).mp hP with rfl | rfl
    · exact ⟨0, Subtype.ext (map_zero f)⟩
    · exact ⟨1, Subtype.ext e1⟩

theorem qTwoCard {D : ℤ} (hd : (D : ℚ) ≠ 0) (hn : ¬ IsSquare D) :
    Nat.card (killed 2 (qCurve D).Point) = 2 := by
  obtain ⟨e⟩ := qNonsquareTwo hd hn
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)

end QuarticAndSexticTwistsMordell
