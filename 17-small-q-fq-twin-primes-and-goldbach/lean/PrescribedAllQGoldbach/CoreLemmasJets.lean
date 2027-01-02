module
public import PrescribedAllQGoldbach.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

variable {K : Type} [Field K]
local notation "R" => Polynomial K
local notation "δ" => Polynomial.derivative

section Binary
variable [Finite K] [CharP K 2]

theorem derivativeSquare (F : R) : δ F = 0 ↔ ∃ G : R, F = G^2 := by
  constructor
  · intro h
    have term (i : ℕ) : ∃ G : R, Polynomial.C (F.coeff i) * Polynomial.X ^ i = G^2 := by
      rcases Nat.even_or_odd i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · obtain ⟨x,hx⟩ := (frobeniusEquiv K 2).surjective (F.coeff (j+j))
        change x^2 = _ at hx
        exact ⟨Polynomial.C x * Polynomial.X ^ j, by rw [← hx, map_pow, mul_pow, pow_add, sq (Polynomial.X ^ j)]⟩
      · have ht := Polynomial.coeff_derivative F (2*j)
        rw [h] at ht
        have two : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
        simp [two] at ht
        exact ⟨0, by simp [← ht]⟩
    have all (s : Finset ℕ) : ∃ G : R, ∑ i ∈ s, Polynomial.C (F.coeff i) * Polynomial.X ^ i = G^2 := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert i s hi ih =>
        obtain ⟨u,hu⟩ := term i
        obtain ⟨v,hv⟩ := ih
        exact ⟨u+v, by rw [Finset.sum_insert hi, hu, hv, CharTwo.add_sq]⟩
    obtain ⟨G,hG⟩ := all (Finset.range (F.natDegree+1))
    exact ⟨G,F.as_sum_range_C_mul_X_pow.trans hG⟩
  · rintro ⟨G,rfl⟩
    have two : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    rw [Polynomial.derivative_sq, two, map_zero, zero_mul, zero_mul]

omit [Finite K] [CharP K 2] in
theorem squareSupport {B C F G : R} (hb : Squarefree B) (hn : B ≠ 0)
    (hc : IsCoprime B C) (h : B * (C * F) = G^2) : B ∣ F := by
  have hd : B ∣ G^2 := ⟨_,h.symm⟩
  obtain ⟨W,hw⟩ := hb.isRadical 2 G hd
  apply hc.dvd_of_dvd_mul_left
  exact ⟨W^2, mul_left_cancel₀ hn (h.trans (by rw [hw]; ring))⟩

theorem logRatioSupport (B₁ B₂ C₁ C₂ : R) (s₁ : Squarefree B₁) (s₂ : Squarefree B₂)
    (n₁ : B₁ ≠ 0) (n₂ : B₂ ≠ 0) (c₁ : IsCoprime B₁ C₁) (c₂ : IsCoprime B₂ C₂)
    (h : δ (C₁*B₂) * (C₂*B₁) - (C₁*B₂) * δ (C₂*B₁) = 0) :
    B₂ ∣ B₁*C₁ ∧ B₁ ∣ B₂*C₂ := by
  rw [sub_eq_add_neg, CharTwo.neg_eq, ← Polynomial.derivative_mul] at h
  obtain ⟨G,hG⟩ := (derivativeSquare _).mp h
  exact ⟨squareSupport s₂ n₂ c₂ (G := G) (by rw [← hG]; ring),
    squareSupport s₁ n₁ c₁ (G := G) (by rw [← hG]; ring)⟩

theorem logRatioSquare (A D : R) (hd : D ≠ 0) :
    δ A * D - A * δ D = 0 ↔ ∃ U V : R, V ≠ 0 ∧ A * V^2 = D * U^2 := by
  rw [sub_eq_add_neg, CharTwo.neg_eq, ← Polynomial.derivative_mul, derivativeSquare]
  constructor
  · rintro ⟨G,hG⟩
    exact ⟨G,D,hd,by rw [← hG]; ring⟩
  · rintro ⟨U,V,hV,h⟩
    apply (derivativeSquare _).mp
    have e : A*D*V^2 = (D*U)^2 := by
      linear_combination D * h
    have de := congrArg Polynomial.derivative e
    rw [Polynomial.derivative_mul,
      (derivativeSquare (V^2)).mpr ⟨V,rfl⟩,
      (derivativeSquare ((D*U)^2)).mpr ⟨_,rfl⟩, mul_zero, add_zero] at de
    exact (mul_eq_zero.mp de).resolve_right (pow_ne_zero 2 hV)
end Binary

theorem jetSeparation (M F : R) (h : IsCoprime M (δ M)) :
    M^2 ∣ F ↔ M ∣ F ∧ M ∣ δ F := by
  constructor
  · rintro ⟨G,rfl⟩
    rw [sq, mul_assoc, Polynomial.derivative_mul]
    exact ⟨dvd_mul_right _ _, dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)⟩
  · rintro ⟨⟨G,rfl⟩,hg⟩
    rw [Polynomial.derivative_mul] at hg
    obtain ⟨U,rfl⟩ := h.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right M (δ G))).mp hg)
    exact ⟨U,by ring⟩

theorem jetLift (M A B : R) (h : IsCoprime M (δ M)) :
    ∃ F : R, M ∣ F-A ∧ M ∣ δ F-B := by
  obtain ⟨u,v,hv⟩ := h
  refine ⟨A + M*(v*(B-δ A)), ⟨v*(B-δ A),by ring⟩, ?_⟩
  rw [map_add, Polynomial.derivative_mul]
  refine ⟨δ (v*(B-δ A)) - u*(B-δ A), ?_⟩
  linear_combination (B - δ A) * hv

theorem jetFibres {S : Type} [CommRing S] [DecidableEq S] [Fintype S] {T : Type} [Fintype T]
    (jet : T ≃ S × S) (a b c : S) (u : Sˣ) :
    Fintype.card {t : T // a + b*(jet t).1 + c*(jet t).1^2 = (u:S)*(jet t).2} =
      Fintype.card S := by
  classical
  apply Fintype.card_congr
  exact {
    toFun := fun t => (jet t.val).1
    invFun := fun x => ⟨jet.symm (x, ↑u⁻¹ * (a+b*x+c*x^2)), by simp [← mul_assoc]⟩
    left_inv := by
      intro t
      apply Subtype.ext
      apply jet.injective
      simp [t.property, ← mul_assoc]
    right_inv := by intro x; simp }

def jetMap (M : R) (t : AdjoinRoot (M^2)) : AdjoinRoot M × AdjoinRoot M :=
  let F := Function.surjInv AdjoinRoot.mk_surjective t
  (AdjoinRoot.mk M F, AdjoinRoot.mk M (δ F))

theorem jetMap_mk (M : R) (h : IsCoprime M (δ M)) (F : R) :
    jetMap M (AdjoinRoot.mk (M^2) F) = (AdjoinRoot.mk M F, AdjoinRoot.mk M (δ F)) := by
  have e := Function.surjInv_eq AdjoinRoot.mk_surjective (AdjoinRoot.mk (M^2) F)
  rw [AdjoinRoot.mk_eq_mk, jetSeparation M _ h, map_sub] at e
  exact Prod.ext (AdjoinRoot.mk_eq_mk.mpr e.1) (AdjoinRoot.mk_eq_mk.mpr e.2)

theorem jetBijective (M : R) (h : IsCoprime M (δ M)) : Function.Bijective (jetMap M) := by
  constructor
  · intro x y
    obtain ⟨F,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨G,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [jetMap_mk M h, jetMap_mk M h, Prod.mk.injEq, AdjoinRoot.mk_eq_mk,
      AdjoinRoot.mk_eq_mk, AdjoinRoot.mk_eq_mk, jetSeparation M _ h, map_sub]
    exact id
  · rintro ⟨x,y⟩
    obtain ⟨A,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨B,rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨F,hF,hG⟩ := jetLift M A B h
    exact ⟨AdjoinRoot.mk _ F, (jetMap_mk M h F).trans
      (Prod.ext (AdjoinRoot.mk_eq_mk.mpr hF) (AdjoinRoot.mk_eq_mk.mpr hG))⟩

theorem jetResidueCount [Fintype K] (M U A B C : R) (hm : M.Monic)
    (hs : Squarefree M) (hu : IsCoprime U M) :
    Nat.card {t : AdjoinRoot (M^2) //
      AdjoinRoot.mk M A + AdjoinRoot.mk M B * (jetMap M t).1 +
      AdjoinRoot.mk M C * (jetMap M t).1^2 = AdjoinRoot.mk M U * (jetMap M t).2} =
      Fintype.card K ^ M.natDegree := by
  classical
  have h : IsCoprime M (δ M) := PerfectField.separable_iff_squarefree.mpr hs
  let E := Equiv.ofBijective _ (jetBijective M h)
  let P := (AdjoinRoot.powerBasis hm.ne_zero).basis.equivFun.toEquiv
  let _ := Fintype.ofEquiv _ P.symm
  let _ := Fintype.ofEquiv _ E.symm
  have unit := hu.map (AdjoinRoot.mk M)
  rw [AdjoinRoot.mk_eq_zero.mpr (dvd_refl M)] at unit
  let u := (unit.isUnit_of_dvd (dvd_zero _)).unit
  have eq := jetFibres E (AdjoinRoot.mk M A) (AdjoinRoot.mk M B) (AdjoinRoot.mk M C) u
  rw [← Nat.card_eq_fintype_card, Fintype.card_congr P] at eq
  simpa only [Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis_dim] using! eq

end
end PrescribedAllQGoldbach
