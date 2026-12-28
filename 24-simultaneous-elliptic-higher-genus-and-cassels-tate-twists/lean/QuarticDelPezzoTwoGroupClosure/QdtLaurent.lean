module
public import QuarticDelPezzoTwoGroupClosure.QdtPencil
public import QuarticDelPezzoTwoGroupClosure.QdtCharacters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {I J K : Type} [Field K] [CharP K 2] [Fintype I]

noncomputable def tint (K : Type) [Field K] [CharP K 2] : Bit →+* K :=
  ZMod.castHom (dvd_refl 2) K

noncomputable def param (K : Type) [Field K] : LaurentSeries K :=
  HahnSeries.single 1 1

omit [CharP K 2] in
theorem param_ne : param K ≠ 0 := by
  intro h
  have e := congrArg (fun x : LaurentSeries K => x.coeff 1) h
  simp [param] at e

theorem two_laurent : CharP (LaurentSeries K) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  simpa only [map_ofNat,map_zero] using
    congrArg (HahnSeries.C (Γ := ℤ) : K →+* LaurentSeries K) (CharTwo.two_eq_zero (R := K))

/-- Independent quadratic perturbations meet the degree bound exactly. -/
def fibre (t : K) (I : Type) := {x : I → K // ∀ i, x i ^ 2 + t * x i = 0}

omit [Fintype I] in
theorem two_roots (t z : K) : z^2+t*z = 0 ↔ z = 0 ∨ z = t := by
  rw [sq, ← add_mul, mul_eq_zero, add_eq_zero_iff_eq_neg, CharTwo.neg_eq, or_comm]

omit [Fintype I] [CharP K 2] in
theorem two_choices (e : Bit →+* K) {t : K} (h : t ≠ 0)
    {u v : Bit} (p : t*e u = t*e v) : u = v :=
  e.injective (mul_left_cancel₀ h p)

omit [Fintype I] in
noncomputable def grid (e : Bit →+* K) {t : K} (h : t ≠ 0) :
    (I → Bit) ≃ fibre t I := by
  classical
  let encode : (I → Bit) → fibre t I := fun x => ⟨fun i => t * e (x i), fun i => by
    rw [two_roots]
    rcases digit (x i) with a|a <;> simp [a]⟩
  refine Equiv.ofBijective encode ⟨fun x y hxy => funext fun i =>
    two_choices e h (congrFun (congrArg Subtype.val hxy) i),?_⟩
  intro x
  use fun i => if x.val i = 0 then 0 else 1
  apply Subtype.ext
  funext i
  change t * e (if x.val i = 0 then 0 else 1) = x.val i
  rcases (two_roots t _).mp (x.property i) with a|a <;> simp [a,h]

theorem degree_count [DecidableEq I] (e : Bit →+* K) {t : K} (h : t ≠ 0) :
    Nat.card (fibre t I) = 2 ^ Fintype.card I := by
  rw [← Nat.card_congr (grid (I := I) e h),Nat.card_eq_fintype_card,
    Fintype.card_fun,ZMod.card]

theorem jacobian_entry (t : K) :
    Polynomial.derivative ((Polynomial.X : Polynomial K)^2 +
      Polynomial.C t * Polynomial.X) = Polynomial.C t := by
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
    Polynomial.derivative_C,Polynomial.derivative_X]
  simp [CharTwo.two_eq_zero]

def perturbed (e : Bit →+* K) (M : J → Matrix I I K) (b : J → Bit)
    (t : K) (U : Set I) : Prop :=
  ∃ x : fibre t I, (∀ i, i ∉ U → x.val i = 0) ∧
    ∀ j, energy (M j) x.val = t ^ 2 * e (b j)

omit [CharP K 2] in
theorem scaling (t : K) (M : Matrix I I K) (x : I → K) :
    energy M (fun i => t*x i) = t^2 * energy M x := by
  simp only [energy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem grid_test (e : Bit →+* K) (M : J → Matrix I I K)
    (hs : ∀ j i l, M j i l = M j l i) (A : J → I → Bit)
    (hd : ∀ j i, M j i i = e (A j i)) (b : J → Bit) (U : Set I)
    {t : K} (ht : t ≠ 0) :
    perturbed e M b t U ↔ ∃ x, (∀ i, i ∉ U → x i = 0) ∧ line A x = b := by
  constructor
  · rintro ⟨y,hy,g⟩
    refine (transfer e M hs A hd b U).mp ⟨fun i => t⁻¹*y.val i,?_,?_⟩
    · intro i hi
      simp [hy i hi]
    · intro j
      rw [scaling, g j, ← mul_assoc, inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 ht), one_mul]
  · rintro ⟨x,hx,rfl⟩
    have hr (i : I) : (t * e (x i))^2 + t * (t * e (x i)) = 0 := by
      rw [two_roots]
      rcases digit (x i) with a|a <;> simp [a]
    refine ⟨⟨fun i => t * e (x i),hr⟩,fun i hi => by simp [hx i hi],fun j => ?_⟩
    change energy (M j) (fun i => t * (e ∘ x) i) = _
    rw [scaling, from_binary e M hs A hd]

theorem laurent_test (e : Bit →+* LaurentSeries K) (M : J → Matrix I I (LaurentSeries K))
    (hs : ∀ j i l, M j i l = M j l i) (A : J → I → Bit)
    (hd : ∀ j i, M j i i = e (A j i)) (b : J → Bit) (U : Set I) :
    perturbed e M b (param K) U ↔ ∃ x, (∀ i, i ∉ U → x i = 0) ∧ line A x = b := by
  let _ : CharP (LaurentSeries K) 2 := two_laurent
  exact grid_test e M hs A hd b U param_ne

end Qdt
