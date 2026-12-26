import AlgebraicLifting.Macaulay.Cancellation

/-! Integral coefficient quotient by primitivity of the full family of correction factors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]

set_option synthInstance.maxSize 1024

def putLast (k : Fin n) : Order n := Equiv.swap k ⟨n-1,by have := k.isLt; omega⟩

theorem putLast_max (k i : Fin n) : putLast k i ≤ putLast k k := by
  rw [putLast,Equiv.swap_apply_left]
  exact Fin.le_def.mpr (by dsimp; have := i.isLt; omega)

theorem omit_block (k : Fin n) {f g : Fin n → Form n R} (he : ∀ i, i ≠ k → f i = g i) :
    minorFor d (putLast k) f = minorFor d (putLast k) g := by
  ext s t
  have hn : first (putLast k) t.val ≠ k := by
    intro h
    have hl := first_le (putLast k) (last_mem (putLast k) t.val)
    rw [h] at hl
    exact (first_ne_last _ _).mpr t.property
      (h.trans ((putLast k).injective (le_antisymm hl (putLast_max _ _))))
  simp only [minorFor,submatrix_apply,matrixFor,of_apply,entry,he _ hn]

def factorPoly (d : Fin n → ℕ) (o : Order n) : CoefRing d :=
  (minorFor d o (genericForm d)).det

theorem factor_at_powers (d : Fin n → ℕ) (o : Order n) :
    specialize d (powers d : Fin n → Form n ℤ) (factorPoly d o) = 1 := by
  rw [factorPoly,map_minor,specialize_forms (powers_hom d),minor_powers,det_one]

theorem factor_ne_zero (d : Fin n → ℕ) (o : Order n) : factorPoly d o ≠ 0 := by
  intro h
  have hh := factor_at_powers d o
  simp [h] at hh

theorem family_excludes {A : Order n → CoefRing d}
    (ha : ∀ (k : Fin n) (φ : CoefRing d →+* CoefRing d),
      (∀ i, i ≠ k → MvPolynomial.map φ (genericForm d i) = genericForm d i) →
      φ (A (putLast k)) = A (putLast k)) (s : CoefIndex d) : s ∉ (A (putLast s.1)).vars := by
  classical
  let g : CoefIndex d → CoefRing d := fun a => if a = s then 0 else X a
  let φ := (bind₁ g).toRingHom
  have he : φ (A (putLast s.1)) = A (putLast s.1) := by
    apply ha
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

theorem family_primitive {A : Order n → CoefRing d}
    (he : ∀ s : CoefIndex d, s ∉ (A (putLast s.1)).vars) (hz : ∀ o, A o ≠ 0)
    (hp : specialize d (powers d : Fin n → Form n ℤ) (A 1) = 1) {p : CoefRing d} (h : ∀ k, p ∣ A k) :
    IsUnit p := by
  classical
  have hzero : p.vars = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    apply he s
    obtain ⟨q,hq⟩ := h (putLast s.1)
    have hn := hz (putLast s.1)
    rw [hq] at hn ⊢
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq
      (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hs)) _)
  have ha := map_dvd (specialize d (powers d : Fin n → Form n ℤ)) (h 1)
  rw [hp,vars_eq_empty_iff_eq_C.mp hzero,specialize,eval₂Hom_C] at ha
  rw [vars_eq_empty_iff_eq_C.mp hzero]
  exact (isUnit_of_dvd_one (show p.coeff 0 ∣ 1 by simpa using ha)).map C

theorem factor_dvd (d : Fin n → ℕ) :
    factorPoly d 1 ∣ (macaulayMatrix d (genericForm d)).det := by
  obtain ⟨a,b,c,hcop,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (macaulayMatrix d (genericForm d)).det (factorPoly d 1) (factor_ne_zero d 1)
  have hc : c ≠ 0 := left_ne_zero_of_mul (hb ▸ factor_ne_zero d 1)
  have hu : IsUnit b := by
    refine family_primitive (A := factorPoly d) ?_ (factor_ne_zero d) (factor_at_powers d 1) ?_
    · refine family_excludes ?_
      intro k φ he
      rw [factorPoly,map_minor,omit_block k he]
    intro k
    apply hcop.symm.dvd_of_dvd_mul_left
    have hx : (matrixFor d k (genericForm d)).det * factorPoly d 1 =
        (macaulayMatrix d (genericForm d)).det * factorPoly d k :=
      (cross_formula d k 1).trans (mul_comm _ _)
    rw [← ha,← hb,mul_left_comm, mul_assoc] at hx
    exact ⟨(matrixFor d k (genericForm d)).det, (mul_left_cancel₀ hc hx).symm.trans (mul_comm _ _)⟩
  rw [← ha,← hb]
  exact mul_dvd_mul_left c (hu.dvd)


def universalRes (d : Fin n → ℕ) (_hd : ∀ i, 0 < d i) : CoefRing d :=
  Classical.choose (factor_dvd d)

theorem determinant_formula (hd : ∀ i, 0 < d i) :
    (macaulayMatrix d (genericForm d)).det =
      (macaulayMinor d (genericForm d)).det * universalRes d hd :=
  Classical.choose_spec (factor_dvd d)

theorem macaulay_quotient (hd : ∀ i, 0 < d i) :
    (macaulayMinor d (genericForm d)).det ≠ 0 ∧
    (macaulayMatrix d (genericForm d)).det =
      (macaulayMinor d (genericForm d)).det * universalRes d hd :=
  ⟨factor_ne_zero d 1,determinant_formula hd⟩

def macaulayResN (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (f : Fin n → Form n R) : R :=
  specialize d f (universalRes d hd)

theorem specialization_formula (hd : ∀ i, 0 < d i) {f : Fin n → Form n R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (macaulayMatrix d f).det = (macaulayMinor d f).det * macaulayResN d hd f := by
  have h := congrArg (specialize d f) (determinant_formula hd)
  rw [macaulayMatrix,macaulayMinor,RingHom.map_det,RingHom.mapMatrix_apply,
    map_matrix, map_mul,map_minor,specialize_forms hf] at h
  exact h

theorem map_macaulayRes {S : Type*} [CommRing S] (φ : R →+* S) (hd : ∀ i, 0 < d i)
    (f : Fin n → Form n R) :
    φ (macaulayResN d hd f) = macaulayResN d hd (fun i => MvPolynomial.map φ (f i)) := by
  unfold macaulayResN specialize
  rw [map_eval₂Hom]
  have he : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  simp only [he,coeff_map]

end AlgebraicLifting.Macaulay
