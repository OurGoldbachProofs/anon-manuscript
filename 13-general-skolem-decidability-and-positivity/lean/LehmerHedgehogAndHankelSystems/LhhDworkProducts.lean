module
public import LehmerHedgehogAndHankelSystems.LhhDworkDeterminant
public import LehmerHedgehogAndHankelSystems.LhhDworkIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries Finset

noncomputable section

/-- Integral substitution in the indicated coefficient ring. -/
def integralArgument (R : Type*) [CommRing R] (G : PowerSeries ℤ) : PowerSeries R :=
  PowerSeries.map (Int.castRingHom R) G

lemma integralArgument_zero {R : Type*} [CommRing R] {G : PowerSeries ℤ}
    (hg : constantCoeff G = 0) : constantCoeff (integralArgument R G) = 0 := by
  rw [integralArgument, ← coeff_zero_eq_constantCoeff, coeff_map,
    coeff_zero_eq_constantCoeff, hg, map_zero]

lemma subst_zero_constant {R : Type*} [CommRing R] {U V : PowerSeries R}
    (hu : constantCoeff U = 0) (hv : constantCoeff V = 0) :
    constantCoeff (subst U V) = 0 := by
  exact (constantCoeff_subst_of_constantCoeff_zero hu V).trans (by rw [hv, map_zero])

lemma subst_linear {R : Type*} [CommRing R] {U : PowerSeries R}
    (hu : constantCoeff U = 0) (V : PowerSeries R) :
    coeff 1 (subst U V) = coeff 1 V * coeff 1 U := by
  rw [series_coeff_subst_finite _ hu, sum_range_succ, sum_range_one]
  simp

lemma map_substitution {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {U : PowerSeries R} (hu : constantCoeff U = 0) (V : PowerSeries R) :
    PowerSeries.map f (subst U V) = subst (PowerSeries.map f U) (PowerSeries.map f V) :=
  map_subst (h := f) (HasSubst.of_constantCoeff_zero' hu) V

lemma map_integralArgument {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (G : PowerSeries ℤ) :
    PowerSeries.map f (integralArgument R G) = integralArgument S G := by
  ext n
  simp [integralArgument]

def artinArgumentLog (p : ℕ) (G : PowerSeries ℤ) : PowerSeries ℚ :=
  subst (integralArgument ℚ G) (artinHasseLog p)

def artinArgument (p : ℕ) (G : PowerSeries ℤ) : PowerSeries ℚ :=
  subst (integralArgument ℚ G) (artinHasse p)

lemma artinArgument_exp (p : ℕ) {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    artinArgument p G = formalExponential (artinArgumentLog p G) :=
  subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (artinHasseLog_zero p))
    (HasSubst.of_constantCoeff_zero' (integralArgument_zero hg)) (exp ℚ)

lemma artinArgumentLog_zero (p : ℕ) {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    constantCoeff (artinArgumentLog p G) = 0 :=
  subst_zero_constant (integralArgument_zero hg) (artinHasseLog_zero p)

variable (q : ℕ) [hq : Fact q.Prime]

lemma argument_lift {V : PowerSeries ℚ} {T : PowerSeries ℤ_[q]}
    (he : PowerSeries.map (algebraMap ℚ ℚ_[q]) V = toPadicSeries q T)
    {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    PowerSeries.map (algebraMap ℚ ℚ_[q]) (subst (integralArgument ℚ G) V) =
      toPadicSeries q (subst (integralArgument ℤ_[q] G) T) := by
  rw [map_substitution _ (integralArgument_zero hg), map_integralArgument, he]
  unfold toPadicSeries
  rw [map_substitution _ (integralArgument_zero hg), map_integralArgument]

theorem artinArgument_integral {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    ∃ T : PowerSeries ℤ_[q], PowerSeries.map (algebraMap ℚ ℚ_[q]) (artinArgument q G) =
      toPadicSeries q T := by
  obtain ⟨T, he⟩ := artinHasse_integral q
  exact ⟨_, argument_lift q he hg⟩

/-- The logarithm of each factor is integral at q away from its own prime.
The linear term is inherited from the argument. -/
theorem artinArgumentLog_lift {p : ℕ} [Fact p.Prime] (h : q ≠ p)
    {G : PowerSeries ℤ} (hg : constantCoeff G = 0) :
    ∃ T : PowerSeries ℤ_[q], constantCoeff T = 0 ∧ coeff 1 T = ↑(coeff 1 G) ∧
      PowerSeries.map (algebraMap ℚ ℚ_[q]) (artinArgumentLog p G) = toPadicSeries q T := by
  obtain ⟨T, ht, h1, he⟩ := artinHasseLog_q_lift q h
  refine ⟨_, subst_zero_constant (integralArgument_zero hg) ht, ?_, argument_lift q he hg⟩
  rw [subst_linear (integralArgument_zero hg), h1, one_mul, integralArgument, coeff_map]
  rfl

theorem artinProduct_lift (S : Finset ℕ) (G : ℕ → PowerSeries ℤ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hqS : q ∉ S) (hg : ∀ p ∈ S, constantCoeff (G p) = 0) :
    ∃ U : PowerSeries ℚ, ∃ T : PowerSeries ℤ_[q], constantCoeff U = 0 ∧
      constantCoeff T = 0 ∧ coeff 1 T = ↑(∑ p ∈ S, coeff 1 (G p)) ∧
      PowerSeries.map (algebraMap ℚ ℚ_[q]) U = toPadicSeries q T ∧
      ∏ p ∈ S, artinArgument p (G p) = formalExponential U := by
  induction S using Finset.induction_on with
  | empty =>
    have he : formalExponential 0 = 1 := by
      simpa using formalExponential_mul_nat (U := 0) (map_zero _) 0
    exact ⟨0, 0, map_zero _, map_zero _, by simp, by simp, by simp [he]⟩
  | @insert p S hps ih =>
    have hp' : Fact p.Prime := ⟨hp p (mem_insert_self _ _)⟩
    have hgp := hg p (mem_insert_self _ _)
    obtain ⟨U,T,hu,ht,h1,he,hf⟩ := ih (fun i hi => hp i (mem_insert_of_mem hi))
      (fun h => hqS (mem_insert_of_mem h)) (fun i hi => hg i (mem_insert_of_mem hi))
    obtain ⟨V,hv,hv1,hv2⟩ := artinArgumentLog_lift q
      (show q ≠ p from fun h => hqS (mem_insert.mpr (Or.inl h))) hgp
    have h0 := artinArgumentLog_zero p hgp
    refine ⟨artinArgumentLog p (G p) + U, V + T, by simp [h0, hu], by simp [hv, ht],
      ?_, ?_, ?_⟩
    · rw [map_add, hv1, h1, sum_insert hps, Int.cast_add]
    · rw [map_add, hv2, he, map_add]
    rw [prod_insert hps, artinArgument_exp p hgp, hf, formalExponential_add h0 hu]

lemma prime_power_factorial_cost (r : ℕ) :
    (q - 1) * multiplicity q (q ^ r).factorial = q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', multiplicity_factorial_mul, mul_add, ih, Nat.sub_mul, one_mul]
    have h := Nat.mul_le_mul_right (q ^ r) hq.out.one_le
    have hp := pow_pos hq.out.pos r
    rw [one_mul] at h
    omega

/-- An exact all-orders loss along a prime-power subsequence. Here m = N+1.
The identity gives v_q(det H_N) / N² = -1/(q-1) at every such N. -/
theorem artinProduct_hankel_loss (S : Finset ℕ) (G : ℕ → PowerSeries ℤ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hqS : q ∉ S) (hg : ∀ p ∈ S, constantCoeff (G p) = 0)
    (h1 : (↑(∑ p ∈ S, coeff 1 (G p)) : ZMod q) ≠ 0)
    {r m : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let F := ∏ p ∈ S, artinArgument p (G p)
    let H : Matrix (Fin m) (Fin m) ℚ := fun i j => coeff (i.val + j.val) F
    H.det ≠ 0 ∧ ((q : ℤ) - 1) * padicValRat q H.det = -((m : ℤ) - 1) ^ 2 := by
  obtain ⟨U,T,hu,ht,hc,he,hf⟩ := artinProduct_lift q S G hp hqS hg
  have hv : PadicInt.toZMod (coeff 1 T) ≠ 0 := by rw [hc, map_intCast]; exact h1
  have hm' : 1 ≤ m := hm.symm ▸ pow_pos hq.out.pos r
  have cost : ((q : ℤ) - 1) * multiplicity q m.factorial = (m : ℤ) - 1 := by
    have h : (q - 1) * multiplicity q m.factorial = m - 1 := by
      rw [hm, prime_power_factorial_cost]
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub hq.out.one_le, ← Nat.cast_mul, h, Nat.cast_sub hm']
  rw [hf]
  intro _ H
  have hx := exponential_hankel_exact q hu ht he hv hr hm
  refine ⟨hx.1, ?_⟩
  have hh : padicValRat q H.det = -(((m - 1) * multiplicity q m.factorial : ℕ) : ℤ) := hx.2
  rw [hh, Nat.cast_mul, Nat.cast_sub hm', Nat.cast_one, mul_neg, mul_left_comm, cost, sq]

#print axioms integralArgument_zero
#print axioms subst_zero_constant
#print axioms subst_linear
#print axioms map_substitution
#print axioms map_integralArgument
#print axioms artinArgument_exp
#print axioms artinArgumentLog_zero
#print axioms argument_lift
#print axioms artinArgument_integral
#print axioms artinArgumentLog_lift
#print axioms artinProduct_lift
#print axioms prime_power_factorial_cost
#print axioms artinProduct_hankel_loss

end
end LehmerHedgehogAndHankelSystems

