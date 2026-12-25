import FixedResidueHughes.IdealAssignments

namespace FixedResidueHughes

open Polynomial Ideal Finset
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R]

/-- The fourth variable is determined. The second equation is written after
clearing unit denominators. -/
abbrev Quad (R : Type) [CommRing R] :=
  {t : R × R × R × R // IsUnit t.1 ∧ IsUnit t.2.1 ∧ IsUnit t.2.2.1 ∧
    IsUnit t.2.2.2 ∧ t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
    (t.1 + t.2.1)*(t.2.2.1*t.2.2.2) = (t.2.2.1 + t.2.2.2)*(t.1*t.2.1)}

theorem quadrupleBound [Finite R] : Nat.card (Quad R) ≤ Nat.card (Core R) := by
  let f : Quad R → Core R := fun t =>
    ⟨(t.val.1,t.val.2.1,t.val.2.2.1),
     eliminate _ _ _ _ t.property.2.2.2.2.1 t.property.2.2.2.2.2⟩
  apply Nat.card_le_card_of_injective f
  rintro ⟨⟨x,y,z,w⟩,h⟩ ⟨⟨a,b,c,d⟩,k⟩ he
  have e : (x,y,z) = (a,b,c) := congrArg (fun t : Core R => t.val) he
  obtain ⟨rfl,rfl,rfl⟩ := (show x = a ∧ y = b ∧ z = c by simpa using e)
  have : w = d := add_left_cancel (h.2.2.2.2.1.symm.trans k.2.2.2.2.1)
  subst d
  rfl

theorem projectedBox [Fintype R] (a b c : Finset R) :
    (allowed (a,b,c)).card ^ 3 ≤
      (Nat.card R)^3 * (a.card*b.card*c.card)^2 := by
  let s := allowed (a,b,c)
  have h (t : ↥s) : (forms t.val).1 ∈ a ∧ (forms t.val).2.1 ∈ b ∧
      (forms t.val).2.2 ∈ c := (mem_filter.mp t.property).2
  let A : ↥s → ↥a := fun t => ⟨_,(h t).1⟩
  let B : ↥s → ↥b := fun t => ⟨_,(h t).2.1⟩
  let C : ↥s → ↥c := fun t => ⟨_,(h t).2.2⟩
  have h₁ : s.card ≤ Nat.card R * (a.card * b.card) := by
    let f : ↥s → R × ↥a × ↥b := fun t => (t.val.1,A t,B t)
    have inj : Function.Injective f := by
      rintro ⟨⟨x,y,z⟩,hx⟩ ⟨⟨u,v,w⟩,hu⟩ he
      simp only [f,A,B,forms,Prod.mk.injEq,Subtype.mk.injEq] at he
      obtain ⟨rfl,h₂,h₃⟩ := he
      simp only [add_right_inj,sub_left_inj] at h₂ h₃
      simp [h₂,h₃]
    simpa only [Nat.card_prod,Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f inj
  have h₂ : s.card ≤ Nat.card R * (a.card * c.card) := by
    let f : ↥s → R × ↥a × ↥c := fun t => (t.val.2.1,A t,C t)
    have inj : Function.Injective f := by
      rintro ⟨⟨x,y,z⟩,hx⟩ ⟨⟨u,v,w⟩,hu⟩ he
      simp only [f,A,C,forms,Prod.mk.injEq,Subtype.mk.injEq] at he
      obtain ⟨rfl,h₁,h₃⟩ := he
      simp only [add_left_inj,sub_left_inj] at h₁ h₃
      simp [h₁,h₃]
    simpa only [Nat.card_prod,Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f inj
  have h₃ : s.card ≤ Nat.card R * (b.card * c.card) := by
    let f : ↥s → R × ↥b × ↥c := fun t => (t.val.2.2,B t,C t)
    have inj : Function.Injective f := by
      rintro ⟨⟨x,y,z⟩,hx⟩ ⟨⟨u,v,w⟩,hu⟩ he
      simp only [f,B,C,forms,Prod.mk.injEq,Subtype.mk.injEq] at he
      obtain ⟨rfl,h₁,h₂⟩ := he
      simp only [sub_right_inj] at h₁ h₂
      simp [h₁,h₂]
    simpa only [Nat.card_prod,Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f inj
  rw [pow_succ,sq]
  exact (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans (by ring_nf; exact le_rfl)

theorem cubicMoment {S : Type} [CommRing S] [IsDedekindDomain S]
    {I : Ideal S} [Finite (S ⧸ I)] (hi : I ≠ 0) :
    Nat.card (Quad (S ⧸ I)) ^ 3 ≤ (idealTau I)^3 * (Nat.card (S ⧸ I))^7 := by
  let := Fintype.ofFinite (S ⧸ I)
  obtain ⟨d,hd⟩ := maximalBox hi
  apply (Nat.pow_le_pow_left (quadrupleBound.trans hd) 3).trans
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  apply (projectedBox (levels d).1 (levels d).2.1 (levels d).2.2).trans
  rw [productQuota hi]
  exact le_of_eq (by ring)

theorem polynomialMoment {K : Type} [Field K] [Finite K] (m : K[X]) (hm : m ≠ 0) :
    Nat.card (Quad (K[X] ⧸ Ideal.span {m})) ^ 3 ≤
      (idealTau (Ideal.span {m}))^3 * (Nat.card (K[X] ⧸ Ideal.span {m}))^7 := by
  rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize m)]
  let := (monic_normalize hm).finite_quotient
  let := Module.finite_of_finite K (M := K[X] ⧸ Ideal.span {normalize m})
  apply cubicMoment
  exact mt Ideal.span_singleton_eq_bot.mp (mt normalize_eq_zero.mp hm)

theorem gaussianFinite {u : GaussianInt} (hu : u ≠ 0) : Finite (GaussMod u) := by
  let f : ℤ × ℤ →ₗ[ℤ] GaussianInt :=
    { toFun := fun z => ⟨z.1,z.2⟩
      map_add' := by intros; rfl
      map_smul' := by
        intro n x
        rw [RingHom.id_apply, zsmul_eq_mul]
        apply Zsqrtd.ext
        · simp
        · simp }
  let := Module.Finite.of_surjective f (fun z => ⟨(z.re,z.im),rfl⟩)
  let := Ring.HasFiniteQuotients.of_module_finite ℤ GaussianInt
  exact Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp hu)

theorem gaussianMoment (u : GaussianInt) (hu : u ≠ 0) :
    Nat.card (Quad (GaussMod u)) ≤
      4 * (Nat.card (GaussMod u))^2 * idealTau (Ideal.span {u}) := by
  let := gaussianFinite hu
  let := Fintype.ofFinite (GaussMod u)
  have hi : Ideal.span {u} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hu
  obtain ⟨d,hd⟩ := maximalBox hi
  apply (quadrupleBound.trans hd).trans
  let b := (levels d).1 ×ˢ (levels d).2.1 ×ˢ (levels d).2.2
  have hb : b.card = (Nat.card (GaussMod u))^2 := by
    simp only [b,card_product,← mul_assoc]
    exact productQuota hi d
  have hm (t) (ht : t ∈ allowed (levels d)) : forms t ∈ b := by
    simpa only [b,mem_product] using (mem_filter.mp ht).2
  have hs : (allowed (levels d)).card ≤ 4*b.card := by
    apply card_le_mul_card_image_of_maps_to hm
    intro z _
    let r := (allowed (levels d)).filter fun t => forms t = z
    let f : ↥r → Fiber z := fun t => ⟨t.val,(mem_filter.mp t.property).2⟩
    have hf : Function.Injective f := fun _ _ he =>
      Subtype.ext (congrArg (fun t : Fiber z => t.val) he)
    rw [← Nat.card_eq_finsetCard r]
    exact (Nat.card_le_card_of_injective f hf).trans (gaussianKernel u z)
  rw [hb] at hs
  exact (Nat.mul_le_mul_left _ hs).trans (le_of_eq (mul_comm _ _))

end
end FixedResidueHughes
