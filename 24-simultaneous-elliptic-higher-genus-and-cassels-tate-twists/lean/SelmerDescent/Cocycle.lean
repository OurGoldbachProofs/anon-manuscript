import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Cocycle
open Module LinearMap Finset
noncomputable section
local notation "k" => ZMod 2
variable {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

def mixed (w : LinearMap.BilinForm k V) (F G : U →ₗ[k] V) : LinearMap.BilinForm k U :=
  w.compl₁₂ F G

lemma isotropic (w : LinearMap.BilinForm k V) (F G : U →ₗ[k] V)
    (A : Submodule k V) (h : A ≤ w.orthogonal A)
    (hf : range F ≤ A) (hg : range G ≤ A) (x y : U) :
    mixed w F G x y = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff.mp (h (hg ⟨y,rfl⟩)) _ (hf ⟨x,rfl⟩)

variable (B : LinearMap.BilinForm k U)
def Coboundary : Prop := ∃ q : U → k, q 0 = 0 ∧ ∀ x y, q (x+y) = q x + q y + B x y

lemma necessity (h : Coboundary B) : ∀ x, B x x = 0 := by
  obtain ⟨q,hq,e⟩ := h
  intro x
  have hxx : x+x = 0 := by
    rw [← two_smul k, show (2:k) = 0 by decide, zero_smul]
  simpa [hxx,hq,CharTwo.add_self_eq_zero] using (e x x).symm

lemma symmetry (h : ∀ x, B x x = 0) (x y : U) : B x y = B y x := by
  have e := h (x+y)
  simp only [map_add, LinearMap.add_apply,h,zero_add,add_zero] at e
  exact ((eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)).symm

variable {ι : Type} [Fintype ι] [LinearOrder ι] (b : Basis ι k U)

def half (i j : ι) := if i < j then B (b i) (b j) else 0

def primitive (x : U) :=
  ∑ i, ∑ j, b.equivFun x i * b.equivFun x j * half B b i j

omit [LinearOrder ι] in
lemma expand (x y : U) :
    B x y = ∑ i, ∑ j, b.equivFun x i * b.equivFun y j * B (b i) (b j) := by
  have he : B x y = B (∑ i, b.equivFun x i • b i) (∑ j, b.equivFun y j • b j) := by
    rw [b.sum_equivFun, b.sum_equivFun]
  rw [he]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

omit [Fintype ι] in
lemma split_matrix (diag : ∀ i, B (b i) (b i) = 0)
    (sym : ∀ i j, i < j → B (b i) (b j) = B (b j) (b i)) (i j : ι) :
    B (b i) (b j) = half B b i j + half B b j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [half,h,h.not_gt]
  · subst j
    simp [half,diag]
  · simp [half,h,h.not_gt,sym j i h]

theorem triangular (diag : ∀ i, B (b i) (b i) = 0)
    (sym : ∀ i j, i < j → B (b i) (b j) = B (b j) (b i)) : Coboundary B := by
  refine ⟨primitive B b, by simp [primitive], ?_⟩
  intro x y
  rw [expand B b x y]
  simp_rw [split_matrix B b diag sym, mul_add, sum_add_distrib]
  conv_rhs =>
    rhs
    rhs
    rw [sum_comm]
  unfold primitive
  simp only [← sum_add_distrib,map_add,Pi.add_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [LinearOrder ι] in
theorem coboundary_iff [FiniteDimensional k U] : Coboundary B ↔ ∀ x, B x x = 0 := by
  refine ⟨necessity B,fun h => ?_⟩
  exact triangular B (Module.finBasis k U) (fun _ => h _) (fun _ _ _ => symmetry B h _ _)

theorem finite_test : (∀ x, B x x = 0) ↔ (∀ i, B (b i) (b i) = 0) ∧
    ∀ i j, i < j → B (b i) (b j) = B (b j) (b i) :=
  ⟨fun h => ⟨fun _ => h _,fun _ _ _ => symmetry B h _ _⟩,
    fun h => necessity B (triangular B b h.1 h.2)⟩

end
end SelmerDescent.Cocycle
