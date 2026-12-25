import AffineShiftedStrip.KlLocal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


noncomputable section

variable {R : Type} [CommRing R]
section
variable [Fintype R] [DecidableEq R]

def kl (ψ : AddChar R ℂ) (a b : R) := ∑ x : Rˣ, ψ (a*x + b*↑(x⁻¹))

abbrev Four (R : Type) [CommRing R] := Rˣ × Rˣ × Rˣ × Rˣ

def dx (t : Four R) : R := (↑t.1 + ↑t.2.1) - (↑t.2.2.1 + ↑t.2.2.2)
def dy (t : Four R) : R :=
  (↑(t.1⁻¹) + ↑(t.2.1⁻¹)) - (↑(t.2.2.1⁻¹) + ↑(t.2.2.2⁻¹))

def solutions (R : Type) [CommRing R] [Fintype R] [DecidableEq R] :=
  ({t : Four R | dx t = 0 ∧ dy t = 0} : Finset (Four R))

theorem expansion (ψ : AddChar R ℂ) (a b : R) :
    (↑(‖kl ψ a b‖ ^ 4) : ℂ) = ∑ t : Four R, ψ (a*dx t + b*dy t) := by
  have h (z : ℂ) : (↑(‖z‖ ^ 4) : ℂ) =
      starRingEnd ℂ z * starRingEnd ℂ z * z * z := by
    rw [show 4 = 2 * 2 by rfl,pow_mul,← Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow,← Complex.mul_conj]
    ring
  rw [h, kl, map_sum]
  simp only [Fintype.sum_prod_type, sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,dx,dy]
  congr 1
  ring

theorem fourthMoment (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) :
    (∑ a : R, ∑ b : R, ‖kl ψ a b‖ ^ 4) =
      (Fintype.card R : ℝ)^2 * #(solutions R) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, expansion]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hsum (t : Four R) :
      (∑ a : R, ∑ b : R, ψ (a*dx t + b*dy t)) =
      if dx t = 0 ∧ dy t = 0 then (Fintype.card R : ℂ)^2 else 0 := by
    simp_rw [AddChar.map_add_eq_mul,← mul_sum,← sum_mul,AddChar.sum_mulShift _ hψ]
    split_ifs <;> grind
  simp_rw [show ∀ a : R, (∑ b : R, ∑ t : Four R, ψ (a*dx t+b*dy t)) =
    ∑ t : Four R, ∑ b : R, ψ (a*dx t+b*dy t) from fun _ => sum_comm]
  rw [sum_comm]
  simp_rw [hsum]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem countSolutions (C : Chain R) :
    #(solutions R) ≤ (C.e+2).choose 2 * C.q^(2*C.e+C.e/3) := by
  refine le_trans ?_ C.countLocus
  refine card_le_card_of_injOn (fun t => ((t.1:R), (t.2.1:R), (t.2.2.1:R))) ?_ ?_
  · rintro ⟨x,y,z,w⟩ ht
    simp only [solutions, mem_coe, mem_filter, mem_univ,true_and,dx,dy,sub_eq_zero] at ht
    exact mem_filter.mpr ⟨mem_univ _, eliminate x y z w ht.1 ht.2⟩
  · rintro ⟨x,y,z,w⟩ ht ⟨x',y',z',w'⟩ ht' he
    simp only [Prod.mk.injEq, Units.val_inj] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp only [solutions, mem_coe, mem_filter, mem_univ,true_and,dx,sub_eq_zero] at ht ht'
    have : w = w' := Units.ext (add_left_cancel (ht.1.symm.trans ht'.1))
    rw [this]

theorem localFourthMoment (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (C : Chain R) :
    (∑ a : R, ∑ b : R, ‖kl ψ a b‖ ^ 4) ≤
      ((C.e+2).choose 2 : ℝ) * (Fintype.card R : ℝ)^4 * C.q^(C.e/3) := by
  rw [fourthMoment ψ hψ]
  have h : (#(solutions R) : ℝ) ≤ ((C.e+2).choose 2 : ℝ) * C.q^(2*C.e+C.e/3) := by
    exact_mod_cast countSolutions C
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [pow_add, mul_comm 2 C.e, pow_mul, C.size,Nat.cast_pow]
  ring

theorem crtFourthMoment {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (C : ∀ i, Chain (S i)) (ψ : ∀ i, AddChar (S i) ℂ) (hψ : ∀ i, (ψ i).IsPrimitive) :
    (∑ a : (∀ i, S i), ∑ b : (∀ i, S i), ‖∏ i, kl (ψ i) (a i) (b i)‖ ^ 4) ≤
      (∏ i, (((C i).e+2).choose 2 : ℝ)) * (Fintype.card (∀ i, S i) : ℝ)^4 *
      ∏ i, ((C i).q : ℝ)^((C i).e/3) := by
  simp only [norm_prod,← prod_pow]
  have h : (∏ i, ∑ a : S i, ∑ b : S i, ‖kl (ψ i) a b‖^4) =
      ∑ a : (∀ i, S i), ∑ b : (∀ i, S i), ∏ i, ‖kl (ψ i) (a i) (b i)‖^4 := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => Fintype.prod_sum _
  rw [← h]
  rw [Fintype.card_pi,Nat.cast_prod,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => localFourthMoment (ψ i) (hψ i) (C i))

theorem scaling (ψ : AddChar R ℂ) (a b : R) (u : Rˣ) :
    kl ψ (a * ↑u) (b * ↑(u⁻¹)) = kl ψ a b := by
  unfold kl
  conv => rhs; rw [← Equiv.sum_comp (Equiv.mulLeft u)]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_mulLeft, mul_inv_rev,Units.val_mul]
  congr 1
  ring

end

def orbitPoint (a b : R) (u : Rˣ) := (a * ↑u, b * ↑(u⁻¹))

theorem orbitEq (a b : R) (u v : Rˣ) :
    orbitPoint a b u = orbitPoint a b v ↔
      a * (↑u - ↑v) = 0 ∧ b * (↑u - ↑v) = 0 := by
  have hf (x y : Rˣ) (h : b * ↑x = b * ↑y) : b * ↑(x⁻¹) = b * ↑(y⁻¹) := by
    linear_combination -(↑(x⁻¹) * (↑(y⁻¹):R)) * h +
      (b * ↑(y⁻¹)) * x.mul_inv - (b * ↑(x⁻¹)) * y.mul_inv
  simp only [orbitPoint,Prod.mk.injEq,mul_sub,sub_eq_zero]
  exact and_congr_right fun _ => ⟨fun h => by simpa using hf u⁻¹ v⁻¹ h, hf u v⟩

variable [Fintype R] [DecidableEq R]

/-- The effective quotient has kernel the simultaneous annihilator. -/
theorem orbitCard {S : Type} [CommRing S] [Fintype S] [DecidableEq S]
    (a b : R) (p : R →+* S) (h : ∀ x, p x = 0 ↔ a*x = 0 ∧ b*x = 0)
    (onto : Function.Surjective (Units.map p.toMonoidHom)) :
    #(univ.image (orbitPoint a b)) = Fintype.card Sˣ := by
  let f := Units.map p.toMonoidHom
  have hf (u v : Rˣ) : orbitPoint a b u = orbitPoint a b v ↔ f u = f v := by
    rw [orbitEq,← h,map_sub,sub_eq_zero]
    exact ⟨fun e => Units.ext e,fun e => congrArg Units.val e⟩
  let l := Function.surjInv (show Function.Surjective f from onto)
  have hl : ∀ y, f (l y) = y := Function.surjInv_eq onto
  have him : univ.image (orbitPoint a b) = univ.image (orbitPoint a b ∘ l) := by
    ext x
    simp only [mem_image,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨u,hu⟩ => ⟨f u,((hf _ _).mpr (hl (f u))).trans hu⟩,
      fun ⟨v,hv⟩ => ⟨l v,hv⟩⟩
  rw [him,card_image_of_injective,card_univ]
  intro y z hyz
  simpa only [hl] using (hf (l y) (l z)).mp hyz

theorem orbitPrimePower {S : Type} [CommRing S] [Fintype S] [DecidableEq S]
    (C : Chain R) (hv : ∀ x, C.v x = C.e ↔ x = 0) (a b : R)
    (p : R →+* S) (hp : ∀ x, p x = 0 ↔ C.e - min (C.v a) (C.v b) ≤ C.v x)
    (onto : Function.Surjective (Units.map p.toMonoidHom)) :
    #(univ.image (orbitPoint a b)) = Fintype.card Sˣ := by
  refine orbitCard a b p ?_ onto
  intro x
  rw [hp,← hv (a*x),← hv (b*x),C.mul,C.mul]
  omega

end
end AffineShiftedStrip.Kloosterman
