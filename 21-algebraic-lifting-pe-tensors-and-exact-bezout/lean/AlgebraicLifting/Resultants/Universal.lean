import AlgebraicLifting.Resultants.Torsion

/-! The quotient over the integral coefficient ring. No division at specialization. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix Finset
set_option synthInstance.maxSize 512

variable {R S : Type*} [CommRing R] [CommRing S] {d : Fin 3 → ℕ}

theorem map_multBlock (φ : R →+* S) (D a b : ℕ) (p : Form R) :
    (multBlock D a b p).map φ = multBlock D a b (MvPolynomial.map φ p) := by
  apply Matrix.ext
  intro i j
  change φ ((p * monomial j.val 1).coeff i.val) = _
  rw [← coeff_map,map_mul,map_monomial,map_one]
  rfl

theorem map_full (φ : R →+* S) (d : Fin 3 → ℕ) (f : Fin 3 → Form R) :
    (fullMatrix d f).map φ = fullMatrix d (fun i => MvPolynomial.map φ (f i)) := by
  apply Matrix.ext
  intro s t
  rcases t with t|(t|t)
  · exact congrArg (fun A => A s t) (map_multBlock φ _ 0 (d 0) (f 0))
  · exact congrArg (fun A => A s t) (map_multBlock φ _ 0 (d 1) (f 1))
  · exact congrArg (fun A => A s t) (map_multBlock φ _ 0 (d 2) (f 2))

theorem map_koszul (φ : R →+* S) (d : Fin 3 → ℕ) (f : Fin 3 → Form R) :
    (koszul d f).map φ = koszul d (fun i => MvPolynomial.map φ (f i)) := by
  apply Matrix.ext
  intro s t
  rcases s with s|(s|s) <;> rcases t with t|(t|t) <;>
    simp only [Matrix.map_apply,koszul,fromRows_apply_inl,fromRows_apply_inr,fromCols_apply_inl,
      fromCols_apply_inr,Matrix.neg_apply,Matrix.zero_apply,map_neg,map_zero] <;>
    rw [← map_multBlock] <;> rfl

theorem map_extractor (φ : R →+* S) (d : Fin 3 → ℕ) (k : Fin 3) :
    (extractor (R := R) d k).map φ = extractor d k := by
  apply Matrix.ext
  intro s t
  rcases s with s|(s|s) <;> simp [extractor,orientation,apply_ite φ]

theorem map_correction (φ : R →+* S) (d : Fin 3 → ℕ) (k : Fin 3) (f : Fin 3 → Form R) :
    φ (correction d k f).det = (correction d k (fun i => MvPolynomial.map φ (f i))).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,correction,Matrix.map_mul,map_extractor,map_koszul]
  rfl

theorem map_macaulay (φ : R →+* S) (d : Fin 3 → ℕ) (f : Fin 3 → Form R) :
    φ (macaulayMatrix d f).det = (macaulayMatrix d (fun i => MvPolynomial.map φ (f i))).det := by
  rw [macaulayMatrix,RingHom.map_det_submatrix,map_full]
  rfl

abbrev CoefIndex (d : Fin 3 → ℕ) := Σ i, Layer (d i) 0
abbrev CoefRing (d : Fin 3 → ℕ) := MvPolynomial (CoefIndex d) ℤ

def genericForm (d : Fin 3 → ℕ) (i : Fin 3) : Form (CoefRing d) :=
  expandLayer (fun s : Layer (d i) 0 => X ⟨i,s⟩)

theorem generic_hom (d : Fin 3 → ℕ) (i : Fin 3) : (genericForm d i).IsHomogeneous (d i) :=
  expandLayer_hom _

def specialize (d : Fin 3 → ℕ) (f : Fin 3 → Form R) : CoefRing d →+* R :=
  eval₂Hom (Int.castRingHom R) fun t => (f t.1).coeff t.2.val

theorem specialize_forms {f : Fin 3 → Form R} (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (fun i => MvPolynomial.map (specialize d f) (genericForm d i)) = f := by
  funext i
  simp only [genericForm,expandLayer,map_sum,map_monomial,specialize,eval₂Hom_X']
  change expandLayer (fun s : Layer (d i) 0 => (f i).coeff s.val) = _
  rw [expandLayer_clip,clip_hom (hf i),ite_eq_left (add_zero _)]

def factorPoly (d : Fin 3 → ℕ) (k : Fin 3) : CoefRing d :=
  (correction d k (genericForm d)).det

theorem factor_at_powers (hd : ∀ i, 0 < d i) (k : Fin 3) :
    specialize d (powers d : Fin 3 → Form ℤ) (factorPoly d k) = 1 := by
  rw [factorPoly,map_correction,specialize_forms (powers_hom d),correction_powers hd,det_one]

theorem factor_ne_zero (hd : ∀ i, 0 < d i) (k : Fin 3) : factorPoly d k ≠ 0 := by
  intro h
  have hh := factor_at_powers hd k
  simp [h] at hh

theorem factor_excludes (s : CoefIndex d) : s ∉ (factorPoly d s.1).vars := by
  classical
  let g : CoefIndex d → CoefRing d := fun a => if a = s then 0 else X a
  let φ := (bind₁ g).toRingHom
  have he : φ (factorPoly d s.1) = factorPoly d s.1 := by
    rw [factorPoly,map_correction]
    apply omit_block
    intro i hi
    simp only [genericForm,expandLayer,map_sum,map_monomial]
    apply sum_congr rfl
    intro t _
    have hn : (⟨i,t⟩ : CoefIndex d) ≠ s := fun h => hi (congrArg Sigma.fst h)
    simp [φ,bind₁_X_right,g,hn]
  intro h
  rw [← he] at h
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp (vars_bind₁ g _ h)
  by_cases e : a = s <;> simp [g,e,Ne.symm] at ha

theorem factor_primitive (hd : ∀ i, 0 < d i) {p : CoefRing d} (h : ∀ k, p ∣ factorPoly d k) :
    IsUnit p := by
  classical
  have hzero : p.vars = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    apply factor_excludes s
    obtain ⟨q,hq⟩ := h s.1
    have hn := factor_ne_zero hd s.1
    rw [hq] at hn ⊢
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq
      (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hs)) _)
  have ha := map_dvd (specialize d (powers d : Fin 3 → Form ℤ)) (h 2)
  rw [factor_at_powers hd,vars_eq_empty_iff_eq_C.mp hzero,specialize,eval₂Hom_C] at ha
  rw [vars_eq_empty_iff_eq_C.mp hzero]
  exact (isUnit_of_dvd_one (show p.coeff 0 ∣ 1 by simpa using ha)).map C

theorem factor_dvd (hd : ∀ i, 0 < d i) :
    factorPoly d 2 ∣ (macaulayMatrix d (genericForm d)).det := by
  obtain ⟨a,b,c,hcop,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (macaulayMatrix d (genericForm d)).det (factorPoly d 2) (factor_ne_zero hd 2)
  have hc : c ≠ 0 := left_ne_zero_of_mul (hb ▸ factor_ne_zero hd 2)
  have hu : IsUnit b := by
    apply factor_primitive hd
    intro k
    apply hcop.symm.dvd_of_dvd_mul_left
    have hx : upperDet d k (genericForm d) * factorPoly d 2 =
        (macaulayMatrix d (genericForm d)).det * factorPoly d k :=
      cross_correction hd (generic_hom d) k
    rw [← ha,← hb,mul_left_comm, mul_assoc] at hx
    exact ⟨upperDet d k (genericForm d), (mul_left_cancel₀ hc hx).symm.trans (mul_comm _ _)⟩
  rw [← ha,← hb]
  exact mul_dvd_mul_left c (hu.dvd)

def universalRes (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) : CoefRing d :=
  Classical.choose (factor_dvd hd)

theorem determinant_formula (hd : ∀ i, 0 < d i) :
    (macaulayMatrix d (genericForm d)).det = factorPoly d 2 * universalRes d hd :=
  Classical.choose_spec (factor_dvd hd)

def macaulayRes (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (f : Fin 3 → Form R) : R :=
  specialize d f (universalRes d hd)

theorem specialization_formula (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (macaulayMatrix d f).det = (correction d 2 f).det * macaulayRes d hd f := by
  have h := congrArg (specialize d f) (determinant_formula hd)
  rw [map_macaulay, map_mul,factorPoly,map_correction,specialize_forms hf] at h
  exact h

end AlgebraicLifting.Resultants
