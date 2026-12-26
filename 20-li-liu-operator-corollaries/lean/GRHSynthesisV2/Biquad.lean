module

public import GRHSynthesisV2.BiquadCharacter
public import GRHSynthesisV2.BiquadLocal
public import GRHSynthesisV2.IdealEuler

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GRHSynthesisV2
noncomputable section
open NumberField GRHDeep GRHSynthesis DirichletCharacter

namespace Biquad

theorem symbol_mul (d e : ℤ) (p : ℕ) :
    (primeSymbol (d*e) p : ℂ) = (primeSymbol d p : ℂ) * (primeSymbol e p : ℂ) := by
  unfold primeSymbol
  split
  · rw [Int.cast_mul,map_mul,Int.cast_mul]
  · rw [jacobiSym.mul_left,Int.cast_mul]

theorem primitive_apply {a : ℕ} (χ : DirichletCharacter ℂ a) (hc : χ.IsPrimitive) (p : ℕ) :
    χ.primitiveCharacter p = χ p := by
  by_cases hu : p.Coprime a
  · have hh : IsCoprime (p:ℤ) a := by simpa [Int.isCoprime_iff_nat_coprime] using hu
    simpa using χ.primitiveCharacter_apply_of_isCoprime hh
  · have hz {d : ℕ} (η : DirichletCharacter ℂ d) : η p = 0 ↔ ¬p.Coprime d := by
      rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime]
    rw [(hz χ).mpr hu,hz,(isPrimitive_def χ).mp hc]
    exact hu

theorem has_prod {s : ℂ} (hs : 1 < s.re) {a : ℕ} [NeZero a] (χ : DirichletCharacter ℂ a) :
    HasProd (fun p : Nat.Primes => (1 - χ p * (p:ℂ)^(-s))⁻¹) (χ.LFunction s) := by
  rw [LFunction_eq_LSeries _ hs]
  exact LSeries_eulerProduct_hasProd _ hs

end Biquad

/-- Dedekind zeta for the compositum of two quadratic fields of coprime
fundamental discriminants. The characters are specified on *all* rational
primes and the third character is the primitive associate of the product. -/
theorem biquadratic_zeta (K : Type*) [Field K] [NumberField K] (A B : IntermediateField ℚ K)
    (ha : Module.finrank ℚ A = 2) (hb : Module.finrank ℚ B = 2)
    (ht : A ⊔ B = ⊤) (hc : IsCoprime (discr A) (discr B))
    (hda : (discr A).IsFundamentalDiscr) (hdb : (discr B).IsFundamentalDiscr) :
    letI : NeZero (discr A).natAbs := ⟨Int.natAbs_ne_zero.mpr hda.ne_zero⟩
    letI : NeZero (discr B).natAbs := ⟨Int.natAbs_ne_zero.mpr hdb.ne_zero⟩
    Module.finrank ℚ K = 4 ∧
    ∃ (χ : DirichletCharacter ℂ (discr A).natAbs) (ψ : DirichletCharacter ℂ (discr B).natAbs),
      letI : NeZero (χ.mul ψ).conductor :=
        ⟨by
          have : NeZero ((discr A).natAbs.lcm (discr B).natAbs) :=
            ⟨by rw [(Int.isCoprime_iff_nat_coprime.mp hc).lcm_eq_mul]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
          exact conductor_ne_zero _⟩
      χ.IsPrimitive ∧ ψ.IsPrimitive ∧ (χ.mul ψ).IsPrimitive ∧ (χ.primitive_mul ψ).IsPrimitive ∧
      (∀ p : ℕ, p.Prime → χ p = (primeSymbol (discr A) p : ℂ)) ∧
      (∀ p : ℕ, p.Prime → ψ p = (primeSymbol (discr B) p : ℂ)) ∧
      (∀ p : ℕ, p.Prime → χ.primitive_mul ψ p = (primeSymbol (discr A * discr B) p : ℂ)) ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta K s =
        riemannZeta s * χ.LFunction s * ψ.LFunction s * (χ.primitive_mul ψ).LFunction s := by
  obtain ⟨χ,hχ,h1⟩ := Biquad.character_exists A ha hda
  obtain ⟨ψ,hψ,h2⟩ := Biquad.character_exists B hb hdb
  have hd := Int.isCoprime_iff_nat_coprime.mp hc
  have : NeZero (discr A).natAbs := ⟨Int.natAbs_ne_zero.mpr hda.ne_zero⟩
  have : NeZero (discr B).natAbs := ⟨Int.natAbs_ne_zero.mpr hdb.ne_zero⟩
  have : NeZero ((discr A).natAbs.lcm (discr B).natAbs) :=
    ⟨by rw [hd.lcm_eq_mul]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have : NeZero (χ.mul ψ).conductor := ⟨conductor_ne_zero _⟩
  have hp := Biquad.product_primitive χ ψ hd hχ hψ
  have h3 (p : ℕ) (h : p.Prime) : χ.primitive_mul ψ p = χ p * ψ p :=
    (Biquad.primitive_apply _ hp p).trans (Biquad.product_apply χ ψ hd p h)
  refine ⟨Biquad.degree K A B ha hb ht hc,χ,ψ,hχ,hψ,hp,primitive_mul_isPrimitive _ _,h1,h2,?_,?_⟩
  · intro p h
    rw [h3 p h,h1 p h,h2 p h,Biquad.symbol_mul]
  · intro s hs
    apply dedekindZeta_of_hasProd K hs
    have hz := (((riemannZeta_eulerProduct_hasProd hs).mul
      (Biquad.has_prod hs χ)).mul (Biquad.has_prod hs ψ)).mul (Biquad.has_prod hs (χ.primitive_mul ψ))
    refine hz.congr_fun fun p => ?_
    rw [h3 p p.property]
    exact Biquad.local_identity K A B ha hb ht hc χ ψ p (h1 p p.property) (h2 p p.property) s

namespace Biquad

theorem algebra_equiv (a b d : ℚ) (h : QuadraticAlgebra.discr a b = d) :
    Nonempty (QuadraticAlgebra ℚ a b ≃ₐ[ℚ] QuadraticAlgebra ℚ d 0) := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  rw [← h]
  exact ⟨QuadraticAlgebra.algEquivDiscrZero _ _⟩

/- Integral closure transport adapted from GRHSynthesis.RealField (Apache-2.0). -/
theorem root_subfield (K : Type*) [Field K] [NumberField K]
    (d : ℤ) (hd : d.IsFundamentalDiscr) (hn : ¬IsSquare d)
    (x : K) (hx : x^2 = (d:K)) :
    ∃ A : IntermediateField ℚ K, x ∈ A ∧ Module.finrank ℚ A = 2 ∧ discr A = d := by
  let : Fact (¬IsSquare (d:ℚ)) := ⟨mt Rat.isSquare_intCast_iff.mp hn⟩
  let L := QuadraticAlgebra ℚ (d:ℚ) 0
  let : NumberField L := NumberField.of_module_finite ℚ L
  let f : L →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨x, by
    rw [← pow_two,hx,zero_smul,add_zero,Algebra.smul_def,map_intCast,mul_one]⟩
  refine ⟨f.fieldRange, ⟨QuadraticAlgebra.omega, ?_⟩,
    f.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans (QuadraticAlgebra.finrank_eq_two _ _),
    (NumberField.discr_eq_discr_of_algEquiv L f.equivFieldRange).symm.trans ?_⟩
  · change (0:ℚ) • (1:K) + (1:ℚ) • x = x
    simp
  let a := d / 4
  let b := d % 4
  have he : QuadraticAlgebra.discr a b = d :=
    QuadraticAlgebra.discr_ediv_emod hd.emod_four_eq_zero_or_one
  let F := QuadraticAlgebra ℚ (a:ℚ) (b:ℚ)
  have ha : QuadraticAlgebra.discr (a:ℚ) (b:ℚ) = (d:ℚ) := by
    rw [QuadraticAlgebra.discr_intCast,he]
  let : Fact (¬ IsSquare (QuadraticAlgebra.discr (a:ℚ) (b:ℚ))) :=
    ⟨ha.symm ▸ (mt Rat.isSquare_intCast_iff.mp hn)⟩
  let : NumberField F := NumberField.of_module_finite ℚ F
  obtain ⟨e⟩ := algebra_equiv _ _ _ ha
  have hc : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b) := he.symm ▸ hd
  let g : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] 𝓞 F :=
    QuadraticAlgebra.Int.algEquivIntegralClosure hc
  let B := QuadraticAlgebra.basis a b
  rw [← NumberField.discr_eq_discr_of_algEquiv F e, ← discr_eq_discr F (B.map g.toLinearEquiv)]
  exact (Algebra.discr_eq_discr_of_algEquiv B g).symm.trans
    (Algebra.discr_quadraticAlgebra.trans he)

end Biquad

open IntermediateField

/-- The formulation with two generators. Coprimality and nonsquareness imply
degree four, and the formula also applies when one discriminant is even. -/
theorem biquadratic_zeta_of_roots (K : Type*) [Field K] [NumberField K] (d e : ℤ)
    (hc : IsCoprime d e) (hda : d.IsFundamentalDiscr) (hdb : e.IsFundamentalDiscr)
    (hd : ¬IsSquare d) (he : ¬IsSquare e) (x y : K) (hx : x^2 = (d:K)) (hy : y^2 = (e:K))
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ = ⊤) :
    letI : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hda.ne_zero⟩
    letI : NeZero e.natAbs := ⟨Int.natAbs_ne_zero.mpr hdb.ne_zero⟩
    Module.finrank ℚ K = 4 ∧
    ∃ (χ : DirichletCharacter ℂ d.natAbs) (ψ : DirichletCharacter ℂ e.natAbs),
      letI : NeZero (χ.mul ψ).conductor :=
        ⟨by
          have : NeZero (d.natAbs.lcm e.natAbs) :=
            ⟨by rw [(Int.isCoprime_iff_nat_coprime.mp hc).lcm_eq_mul]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
          exact conductor_ne_zero _⟩
      χ.IsPrimitive ∧ ψ.IsPrimitive ∧ (χ.mul ψ).IsPrimitive ∧ (χ.primitive_mul ψ).IsPrimitive ∧
      (∀ p : ℕ, p.Prime → χ p = (primeSymbol d p : ℂ)) ∧
      (∀ p : ℕ, p.Prime → ψ p = (primeSymbol e p : ℂ)) ∧
      (∀ p : ℕ, p.Prime → χ.primitive_mul ψ p = (primeSymbol (d * e) p : ℂ)) ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta K s =
        riemannZeta s * χ.LFunction s * ψ.LFunction s * (χ.primitive_mul ψ).LFunction s := by
  obtain ⟨A,hx',ha,h₁⟩ := Biquad.root_subfield K d hda hd x hx
  obtain ⟨B,hy',hb,h₂⟩ := Biquad.root_subfield K e hdb he y hy
  have htop : A ⊔ B = ⊤ := top_unique (ht ▸ sup_le_sup
    (adjoin_simple_le_iff.mpr hx') (adjoin_simple_le_iff.mpr hy'))
  subst d e
  exact biquadratic_zeta K A B ha hb htop hc hda hdb

end
end GRHSynthesisV2
