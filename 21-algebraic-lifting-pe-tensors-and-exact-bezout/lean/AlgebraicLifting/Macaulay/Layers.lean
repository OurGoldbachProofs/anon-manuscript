import Mathlib

/-! Homogeneous coordinates in a form in any number of variables. A negative degree has no coordinates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

variable {n : ℕ}

open MvPolynomial Finset Matrix

abbrev Form (n : ℕ) (R : Type*) [CommRing R] := MvPolynomial (Fin n) R

def layers (n D a : ℕ) : Finset (Fin n →₀ ℕ) :=
  if a ≤ D then univ.finsuppAntidiag (D-a) else ∅

abbrev Layer (n D a : ℕ) := ↥(layers n D a)

theorem mem_layers {D a : ℕ} {s : Fin n →₀ ℕ} :
    s ∈ layers n D a ↔ s.degree + a = D := by
  simp only [layers,Finsupp.degree_eq_sum]
  split_ifs with h
  · simp
    change (∑ i, s i) = D - a ↔ _
    omega
  · simp only [notMem_empty, false_iff]
    exact fun e => h (e ▸ Nat.le_add_left _ _)

theorem layer_degree {D a : ℕ} (s : Layer n D a) : s.val.degree + a = D :=
  mem_layers.mp s.property

variable {R : Type*} [CommRing R] {D a b : ℕ}

def clip (D a : ℕ) (p : Form n R) : Form n R :=
  if a ≤ D then homogeneousComponent (D-a) p else 0

theorem coeff_clip (D a : ℕ) (p : Form n R) (s : Fin n →₀ ℕ) :
    (clip D a p).coeff s = if s.degree + a = D then p.coeff s else 0 := by
  unfold clip
  split_ifs <;> simp [coeff_homogeneousComponent] <;> omega

theorem clip_add (D a : ℕ) (p q : Form n R) :
    clip D a (p+q) = clip D a p + clip D a q := by
  unfold clip
  split_ifs <;> simp

theorem clip_hom {p : Form n R} (hp : p.IsHomogeneous b) (D a : ℕ) :
    clip D a p = if b+a = D then p else 0 := by
  ext s
  rw [coeff_clip]
  split_ifs <;> first | rfl | exact hp.coeff_eq_zero (by omega) | exact (hp.coeff_eq_zero (by omega)).symm

theorem clip_mul {p : Form n R} (hp : p.IsHomogeneous b) (D a : ℕ) (q : Form n R) :
    clip D a (p*q) = p * clip D (a+b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial s r =>
    have hm := isHomogeneous_monomial r (n := s.degree) rfl
    rw [clip_hom (hp.mul hm), clip_hom hm]
    split_ifs <;> first | rfl | omega | rw [mul_zero]
  | add u v hu hv => rw [mul_add, clip_add, hu,hv,clip_add,mul_add]

theorem clip_mul_self {p : Form n R} (hp : p.IsHomogeneous a) (q : Form n R) :
    clip a 0 (p*q) = p * C (eval 0 q) := by
  rw [clip_mul hp, zero_add, clip, ite_eq_left le_rfl, Nat.sub_self,
    homogeneousComponent_zero,eval_zero,constantCoeff_eq]

def expandLayer (v : Layer n D a → R) : Form n R :=
  ∑ s, monomial s.val (v s)

theorem coeff_expandLayer (v : Layer n D a → R) (s : Layer n D a) :
    (expandLayer v).coeff s.val = v s := by
  simp [expandLayer,coeff_monomial]

theorem expandLayer_injective : Function.Injective (expandLayer (n := n) (R := R) (D := D) (a := a)) := by
  intro u v h
  funext s
  rw [← coeff_expandLayer u s, h, coeff_expandLayer]

theorem expandLayer_add (u v : Layer n D a → R) :
    expandLayer (u+v) = expandLayer u + expandLayer v := by
  simp [expandLayer,sum_add_distrib]

theorem expandLayer_neg (v : Layer n D a → R) : expandLayer (-v) = -expandLayer v := by
  simp [expandLayer,sum_neg_distrib]

theorem expandLayer_zero (D a : ℕ) : expandLayer (n := n) (R := R) (D := D) (a := a) 0 = 0 := by
  simp [expandLayer]

theorem expandLayer_hom (v : Layer n D a → R) : (expandLayer v).IsHomogeneous (D-a) := by
  apply IsHomogeneous.sum
  intro s _
  apply isHomogeneous_monomial
  have := layer_degree s
  omega

theorem expandLayer_clip (D a : ℕ) (p : Form n R) :
    expandLayer (fun s : Layer n D a => p.coeff s.val) = clip D a p := by
  ext t
  rw [coeff_clip]
  split_ifs with ht
  · exact coeff_expandLayer _ (⟨t,mem_layers.mpr ht⟩ : Layer n D a)
  unfold expandLayer
  rw [coeff_sum]
  apply sum_eq_zero
  intro s _
  have hs : s.val ≠ t := fun e => ht (e ▸ layer_degree s)
  simp [coeff_monomial, hs]

theorem clip_expandLayer (v : Layer n D a → R) : clip D a (expandLayer v) = expandLayer v := by
  rw [← expandLayer_clip]
  exact congrArg expandLayer (funext (coeff_expandLayer v))


end AlgebraicLifting.Macaulay
