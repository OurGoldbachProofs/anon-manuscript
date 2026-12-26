import AlgebraicLifting.Resultants.SaturationStep
import AlgebraicLifting.Resultants.Universal

/-! Universal regular sequences via translation of a single coefficient and McCoy's lemma. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Finset

section Translation
variable {A : Type*} [CommRing A] {I : Ideal A} {φ : A →+* Polynomial A}

def stable (I : Ideal A) (φ : A →+* Polynomial A) : Prop :=
  Ideal.map φ I ≤ Ideal.map Polynomial.C I

theorem stable_bot (φ : A →+* Polynomial A) : stable ⊥ φ := by
  simp [stable]

theorem stable_adjoin {p : A} (hI : stable I φ) (hp : φ p = Polynomial.C p) :
    stable (adjoinOne I p) φ := by
  unfold stable adjoinOne
  rw [Ideal.map_sup,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,
    Set.image_singleton,hp]
  exact sup_le_sup hI le_rfl

theorem translate_cancel {p a : A} (hI : stable I φ)
    (hφ : (Polynomial.evalRingHom 0).comp φ = RingHom.id A)
    (hp : (φ p).coeff 1 = a) (ha : cancellable I a) : cancellable I p := by
  let π := Ideal.Quotient.mk I
  let g := Polynomial.mapRingHom π
  have hn : π a ∈ nonZeroDivisors (A ⧸ I) := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [mul_comm,← map_mul]
    exact fun he => Ideal.Quotient.eq_zero_iff_mem.mpr
      (ha b (Ideal.Quotient.eq_zero_iff_mem.mp he))
  have hreg : g (φ p) ∈ nonZeroDivisors _ := by
    apply Polynomial.mem_nonZeroDivisors_of_coeff_mem 1
    change (Polynomial.map π (φ p)).coeff 1 ∈ _
    rwa [Polynomial.coeff_map,hp]
  have hker : Ideal.map Polynomial.C I ≤ RingHom.ker g := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change Polynomial.map π (Polynomial.C z) = 0
    rw [Polynomial.map_C, show π z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero]
  intro q hq
  have he : g (φ (p*q)) = 0 := hker (hI (Ideal.mem_map_of_mem _ hq))
  rw [map_mul,map_mul] at he
  have he' : Polynomial.map π (φ q) = 0 := hreg.1 _ he
  have hm : Polynomial.eval 0 (φ q) = q := DFunLike.congr_fun hφ q
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π q = 0
  rw [← hm,← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_map,he']
  simp

end Translation

section Coordinates
variable {R : Type*} [CommRing R]

def moveCoordinate (i : Fin 3) : Form R →+* Polynomial (Form R) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) +
    if i = j then Polynomial.X else 0)

theorem moveCoordinate_other {i j : Fin 3} (h : i ≠ j) :
    moveCoordinate i (X j : Form R) = Polynomial.C (X j) := by
  simp [moveCoordinate,h]

theorem coordinate_cancel {I : Ideal (Form R)} {i : Fin 3}
    (hI : stable I (moveCoordinate i)) : cancellable I (X i) := by
  apply translate_cancel (a := 1) hI
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [moveCoordinate,Polynomial.coe_evalRingHom]
    intro j
    by_cases h : i = j <;> simp [moveCoordinate,h,Polynomial.coe_evalRingHom]
  · simp [moveCoordinate]
  intro p hp
  simpa using hp

end Coordinates

variable {d : Fin 3 → ℕ}

def markedIndex (d : Fin 3 → ℕ) (i k : Fin 3) : CoefIndex d :=
  ⟨i, Finsupp.single k (d i), by simp [mem_layers]⟩

def moveCoefficient (d : Fin 3 → ℕ) (i k : Fin 3) :
    Form (CoefRing d) →+* Polynomial (Form (CoefRing d)) :=
  eval₂Hom (eval₂Hom (Int.castRingHom _) (fun s : CoefIndex d =>
    Polynomial.C (C (X s)) + if s = markedIndex d i k then Polynomial.X else 0))
    (fun j => Polynomial.C (X j))

theorem moveCoefficient_X (d : Fin 3 → ℕ) (i k j : Fin 3) :
    moveCoefficient d i k (X j) = Polynomial.C (X j) := by
  rw [moveCoefficient,eval₂Hom_X']

theorem moveCoefficient_eval (d : Fin 3 → ℕ) (i k : Fin 3) :
    (Polynomial.evalRingHom 0).comp (moveCoefficient d i k) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    intro s
    by_cases h : s = markedIndex d i k <;>
      simp [moveCoefficient,Polynomial.coe_evalRingHom,h]
  intro j
  simp [moveCoefficient_X,Polynomial.coe_evalRingHom]

theorem translate_generic (d : Fin 3 → ℕ) (i k j : Fin 3) :
    moveCoefficient d i k (genericForm d j) = Polynomial.C (genericForm d j) +
      if i = j then Polynomial.X * Polynomial.C ((X k : Form (CoefRing d)) ^ d j) else 0 := by
  classical
  simp only [genericForm,expandLayer,moveCoefficient,map_sum,eval₂Hom_C,eval₂Hom_X',
    monomial_eq,map_mul,map_finsuppProd,map_pow,add_mul,sum_add_distrib]
  congr 1
  by_cases h : i = j
  · subst j
    let a : Layer (d i) 0 := (markedIndex d i k).2
    have hi (s : Layer (d i) 0) :
        ((⟨i,s⟩ : CoefIndex d) = markedIndex d i k) ↔ s = a := by
      change Sigma.mk i s = (Sigma.mk i a : CoefIndex d) ↔ _
      simp
    simp only [hi, ite_mul,zero_mul, sum_ite_eq',mem_univ,↓reduceIte]
    simp only [a,markedIndex]
    rw [Finsupp.prod_single_index]
    exact pow_zero _
  have hi (s : Layer (d j) 0) : (⟨j,s⟩ : CoefIndex d) ≠ markedIndex d i k :=
    fun e => h (congrArg Sigma.fst e).symm
  simp [hi,h]

theorem moveCoefficient_other (d : Fin 3 → ℕ) {i j : Fin 3} (k : Fin 3) (h : i ≠ j) :
    moveCoefficient d i k (genericForm d j) = Polynomial.C (genericForm d j) := by
  simp [translate_generic,h]

theorem generic_cancel {I : Ideal (Form (CoefRing d))} {i k : Fin 3}
    (hx : cancellable I (X k)) (hI : stable I (moveCoefficient d i k)) :
    cancellable I (genericForm d i) := by
  apply translate_cancel hI (moveCoefficient_eval _ _ _) _ (cancellable_pow hx (d i))
  rw [translate_generic,ite_eq_left rfl,Polynomial.coeff_add,Polynomial.coeff_X_mul]
  simp only [Polynomial.coeff_C, one_ne_zero,↓reduceIte,zero_add]

end AlgebraicLifting.Resultants
