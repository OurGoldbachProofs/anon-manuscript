import Mathlib

/-! Homogeneous coordinates in a ternary form. A negative degree has no coordinates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Finset Matrix

abbrev Form (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R

def layers (D a : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  if a ≤ D then univ.finsuppAntidiag (D-a) else ∅

abbrev Layer (D a : ℕ) := ↥(layers D a)

theorem mem_layers {D a : ℕ} {s : Fin 3 →₀ ℕ} :
    s ∈ layers D a ↔ s.degree + a = D := by
  simp only [layers,Finsupp.degree_eq_sum]
  split_ifs with h
  · simp
    change (∑ i, s i) = D - a ↔ _
    omega
  · simp only [notMem_empty, false_iff]
    exact fun e => h (e ▸ Nat.le_add_left _ _)

theorem layer_degree {D a : ℕ} (s : Layer D a) : s.val.degree + a = D :=
  mem_layers.mp s.property

theorem card_layer (D a : ℕ) :
    Fintype.card (Layer D a) = (D+2-a).choose 2 := by
  rw [Fintype.card_coe, layers]
  split_ifs with h
  · rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,
      show 3+(D-a)-1 = (D-a)+2 by omega,Nat.choose_symm_add,
      show D+2-a = D-a+2 by omega]
  · rw [card_empty,Nat.choose_eq_zero_of_lt (by omega)]

variable {R : Type*} [CommRing R] {D a b : ℕ}

def clip (D a : ℕ) (p : Form R) : Form R :=
  if a ≤ D then homogeneousComponent (D-a) p else 0

theorem coeff_clip (D a : ℕ) (p : Form R) (s : Fin 3 →₀ ℕ) :
    (clip D a p).coeff s = if s.degree + a = D then p.coeff s else 0 := by
  unfold clip
  split_ifs <;> simp [coeff_homogeneousComponent] <;> omega

theorem clip_add (D a : ℕ) (p q : Form R) :
    clip D a (p+q) = clip D a p + clip D a q := by
  unfold clip
  split_ifs <;> simp

theorem clip_hom {p : Form R} (hp : p.IsHomogeneous b) (D a : ℕ) :
    clip D a p = if b+a = D then p else 0 := by
  ext s
  rw [coeff_clip]
  split_ifs <;> first | rfl | exact hp.coeff_eq_zero (by omega) | exact (hp.coeff_eq_zero (by omega)).symm

theorem clip_mul {p : Form R} (hp : p.IsHomogeneous b) (D a : ℕ) (q : Form R) :
    clip D a (p*q) = p * clip D (a+b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial s r =>
    have hm := isHomogeneous_monomial r (n := s.degree) rfl
    rw [clip_hom (hp.mul hm), clip_hom hm]
    split_ifs <;> first | rfl | omega | rw [mul_zero]
  | add u v hu hv => rw [mul_add, clip_add, hu,hv,clip_add,mul_add]

theorem clip_mul_self {p : Form R} (hp : p.IsHomogeneous a) (q : Form R) :
    clip a 0 (p*q) = p * C (eval 0 q) := by
  rw [clip_mul hp, zero_add, clip, ite_eq_left le_rfl, Nat.sub_self,
    homogeneousComponent_zero,eval_zero,constantCoeff_eq]

def expandLayer (v : Layer D a → R) : Form R :=
  ∑ s, monomial s.val (v s)

theorem coeff_expandLayer (v : Layer D a → R) (s : Layer D a) :
    (expandLayer v).coeff s.val = v s := by
  simp [expandLayer,coeff_monomial]

theorem expandLayer_injective : Function.Injective (expandLayer (R := R) (D := D) (a := a)) := by
  intro u v h
  funext s
  rw [← coeff_expandLayer u s, h, coeff_expandLayer]

theorem expandLayer_add (u v : Layer D a → R) :
    expandLayer (u+v) = expandLayer u + expandLayer v := by
  simp [expandLayer,sum_add_distrib]

theorem expandLayer_neg (v : Layer D a → R) : expandLayer (-v) = -expandLayer v := by
  simp [expandLayer,sum_neg_distrib]

theorem expandLayer_zero (D a : ℕ) : expandLayer (R := R) (D := D) (a := a) 0 = 0 := by
  simp [expandLayer]

theorem expandLayer_hom (v : Layer D a → R) : (expandLayer v).IsHomogeneous (D-a) := by
  apply IsHomogeneous.sum
  intro s _
  apply isHomogeneous_monomial
  have := layer_degree s
  omega

theorem expandLayer_clip (D a : ℕ) (p : Form R) :
    expandLayer (fun s : Layer D a => p.coeff s.val) = clip D a p := by
  ext t
  rw [coeff_clip]
  split_ifs with ht
  · exact coeff_expandLayer _ (⟨t,mem_layers.mpr ht⟩ : Layer D a)
  unfold expandLayer
  rw [coeff_sum]
  apply sum_eq_zero
  intro s _
  have hs : s.val ≠ t := fun e => ht (e ▸ layer_degree s)
  simp [coeff_monomial, hs]

theorem clip_expandLayer (v : Layer D a → R) : clip D a (expandLayer v) = expandLayer v := by
  rw [← expandLayer_clip]
  exact congrArg expandLayer (funext (coeff_expandLayer v))

def multBlock (D a b : ℕ) (p : Form R) : Matrix (Layer D a) (Layer D b) R :=
  Matrix.of fun i j => (p * monomial j.val 1).coeff i.val

theorem multBlock_apply (D a c : ℕ) {p : Form R} (hp : p.IsHomogeneous b)
    (h : a+b = c) (v : Layer D c → R) :
    expandLayer (multBlock D a c p *ᵥ v) = p * expandLayer v := by
  have eq : multBlock D a c p *ᵥ v =
      fun s : Layer D a => (p * expandLayer v).coeff s.val := by
    ext s
    rw [expandLayer,Finset.mul_sum,coeff_sum]
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro t _
    rw [show monomial t.val (v t) = (C (v t) * monomial t.val 1 : Form R) by
      rw [C_mul_monomial, mul_one],mul_left_comm,coeff_C_mul,mul_comm]
    rfl
  rw [eq,expandLayer_clip,clip_mul hp,h,clip_expandLayer]

end AlgebraicLifting.Resultants
