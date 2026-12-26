import AlgebraicLifting.Resultants.Universal

/-! Specialization at the exceptional locus of the Macaulay denominator.
The deformation argument works with zero divisors as well. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix
set_option maxHeartbeats 350000

variable {R S : Type*} [CommRing R] [CommRing S] {d : Fin 3 → ℕ}

theorem map_macaulayRes (φ : R →+* S) (hd : ∀ i, 0 < d i) (f : Fin 3 → Form R) :
    φ (macaulayRes d hd f) = macaulayRes d hd (fun i => MvPolynomial.map φ (f i)) := by
  unfold macaulayRes specialize
  rw [map_eval₂Hom]
  have he : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  simp only [he,coeff_map]

theorem resultant_dvd_minor (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (c : Rows d → Cols d) :
    macaulayRes d hd f ∣ ((fullMatrix d f).submatrix id c).det := by
  have h := cross_minor hd (generic_hom d) c
  rw [determinant_formula hd,← factorPoly,mul_assoc,mul_comm _ (factorPoly d 2)] at h
  have hh := (mul_left_cancel₀ (factor_ne_zero hd 2) h).symm
  have he := congrArg (specialize d f) hh
  rw [RingHom.map_det_submatrix,map_full,specialize_forms hf,map_mul] at he
  exact ⟨_,he⟩

theorem resultant_zero_implies_root {K : Type} [Field K] [IsAlgClosed K]
    (hd : ∀ i, 0 < d i) {f : Fin 3 → Form K} (hf : ∀ i, (f i).IsHomogeneous (d i))
    (h : macaulayRes d hd f = 0) : projectiveZero f := by
  apply (all_minors_iff hd hf).mp
  intro c
  exact zero_dvd_iff.mp (h ▸ resultant_dvd_minor hd hf c)

theorem determinant_kills {f : Fin 3 → Form R} (hf : ∀ i, (f i : Form R).IsHomogeneous (d i))
    {x : Fin 3 → R} (hz : ∀ i, eval x (f i) = 0) (j : Fin 3) :
    (macaulayMatrix d f).det * x j ^ critical d = 0 := by
  have hle : Ideal.span (Set.range f) ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  have he := RingHom.mem_ker.mp (hle (eliminate_macaulay hf j))
  rwa [map_mul,eval_C,map_pow,eval_X] at he

def axis (R : Type*) [CommRing R] (j : Fin 3) : R := if j = 2 then 1 else 0

def endpoint (d : Fin 3 → ℕ) (i : Fin 3) : Form R :=
  if i = 2 then 0 else powers d i

theorem endpoint_zero (hd : ∀ i, 0 < d i) (i : Fin 3) :
    eval (axis R) (endpoint d i) = 0 := by
  by_cases h : i = 2
  · simp [endpoint,h]
  simp [endpoint,powers,h,axis,zero_pow (hd i).ne']

theorem correction_endpoint (hd : ∀ i, 0 < d i) :
    (correction d 2 (endpoint d : Fin 3 → Form R)).det = 1 := by
  have he : ∀ i, i ≠ (2 : Fin 3) → (endpoint d i : Form R) = powers d i :=
    fun i hi => by simp [endpoint,hi]
  rw [omit_block 2 he,correction_powers hd,det_one]

theorem deform_zero (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R} (y : Fin 3 → Polynomial R)
    (h : Fin 3 → Form (Polynomial R)) (hh : ∀ i, (h i).IsHomogeneous (d i))
    (hz : ∀ i, eval y (h i) = 0)
    (hy : Polynomial.eval 0 (y 2) = 1)
    (h₀ : (fun i => MvPolynomial.map (Polynomial.evalRingHom 0) (h i)) = endpoint d)
    (h₁ : (fun i => MvPolynomial.map (Polynomial.evalRingHom 1) (h i)) = f) :
    macaulayRes d hd f = 0 := by
  let w := (correction d 2 h).det * y 2 ^ critical d
  have hw : Polynomial.evalRingHom 0 w = 1 := by
    unfold w
    rw [map_mul,map_correction,h₀,correction_endpoint hd,map_pow]
    rw [show Polynomial.evalRingHom 0 (y 2) = 1 from hy,one_pow,one_mul]
  have hw' : w.coeff 0 = 1 := (Polynomial.coeff_zero_eq_eval_zero _).trans hw
  have hn := Polynomial.mem_nonZeroDivisors_of_coeff_mem (p := w) 0
    (by rw [hw']; exact one_mem _)
  have he : macaulayRes d hd h * w = 0 := by
    unfold w
    rw [← mul_assoc,mul_comm (macaulayRes _ _ _),
      ← specialization_formula hd hh]
    exact determinant_kills hh hz 2
  have hz' := congrArg (Polynomial.evalRingHom 1) (hn.2 _ he)
  rwa [map_macaulayRes,h₁,map_zero] at hz'

theorem chart_zero (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R} (hf : ∀ i, (f i).IsHomogeneous (d i))
    {x : Fin 3 → R} (hz : ∀ i, eval x (f i) = 0) {k : Fin 3} (hk : x k = 1) :
    macaulayRes d hd f = 0 := by
  let t := (Polynomial.X : Polynomial R)
  let c := Polynomial.C (1 - x 2)
  let L : Form (Polynomial R) := X 2 + C c * X k
  let y := fun i => t * Polynomial.C (x i) + (1-t) * Polynomial.C (axis R i)
  let g := fun i => C t * MvPolynomial.map Polynomial.C (f i) +
      C (1-t) * MvPolynomial.map Polynomial.C (endpoint d i)
  let h := fun i => g i - C (eval y (g i)) * L ^ d i
  have hl : eval y L = 1 := by
    simp only [L,map_add,eval_X,map_mul,eval_C,y,hk,map_one,c,map_sub,axis]
    by_cases e : k = 2
    · subst k
      simp [hk]
    simp [e]
    ring
  have hg (i : Fin 3) : (g i).IsHomogeneous (d i) := by
    have he : (endpoint d i : Form R).IsHomogeneous (d i) := by
      unfold endpoint
      split_ifs
      · exact isHomogeneous_zero _ _ _
      exact powers_hom d i
    exact ((hf i |>.map Polynomial.C).C_mul _).add ((he.map Polynomial.C).C_mul _)
  have hh (i : Fin 3) : (h i).IsHomogeneous (d i) := by
    have hl' : L.IsHomogeneous 1 := (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    apply (hg i).sub
    simpa only [one_mul] using (hl'.pow (d i)).C_mul (eval y (g i))
  have hy₀ : (Polynomial.evalRingHom 0 : Polynomial R →+* R) ∘ y = axis R := by
    funext i
    simp [Function.comp_apply,y,t,Polynomial.coe_evalRingHom]
  have hy₁ : (Polynomial.evalRingHom 1 : Polynomial R →+* R) ∘ y = x := by
    funext i
    simp [Function.comp_apply,y,t,Polynomial.coe_evalRingHom]
  have evalC (a : R) : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id R :=
    RingHom.ext fun _ => Polynomial.eval_C
  refine deform_zero hd y h hh (fun i => by simp [h,hl]) ?_ ?_ ?_
  · simp [y,t,axis]
  · funext i
    unfold h
    rw [map_sub,map_mul,map_C,map_eval,hy₀]
    have eg : MvPolynomial.map (Polynomial.evalRingHom 0) (g i) = endpoint d i := by
      simp [g,t,MvPolynomial.map_map,Polynomial.coe_evalRingHom,evalC,MvPolynomial.map_id]
    rw [eg,endpoint_zero hd,map_zero,zero_mul,sub_zero]
  · funext i
    unfold h
    rw [map_sub,map_mul,map_C,map_eval,hy₁]
    have eg : MvPolynomial.map (Polynomial.evalRingHom 1) (g i) = f i := by
      simp [g,t,MvPolynomial.map_map,Polynomial.coe_evalRingHom,evalC,MvPolynomial.map_id]
    rw [eg,hz,map_zero,zero_mul,sub_zero]

theorem resultant_zero_of_root {K : Type} [Field K] (hd : ∀ i, 0 < d i)
    {f : Fin 3 → Form K} (hf : ∀ i, (f i).IsHomogeneous (d i)) (hz : projectiveZero f) :
    macaulayRes d hd f = 0 := by
  obtain ⟨x,hx,hf'⟩ := hz
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  exact chart_zero hd hf (x := (x k)⁻¹ • x) (k := k)
    (fun i => by rw [(hf i).eval_smul,hf',mul_zero]) (inv_mul_cancel₀ hk)

theorem macaulay_iff {K : Type} [Field K] [IsAlgClosed K]
    (hd : ∀ i, 0 < d i) {f : Fin 3 → Form K} (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    macaulayRes d hd f = 0 ↔ ∃ x : Fin 3 → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 :=
  ⟨resultant_zero_implies_root hd hf,resultant_zero_of_root hd hf⟩

end AlgebraicLifting.Resultants
