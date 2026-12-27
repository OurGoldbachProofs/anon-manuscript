import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

variable {A I : Type*} [AddCommGroup A] [Module ℝ A]

def euclid {J : Type*} [Fintype J] (b : Module.Basis J ℝ A) : LinearMap.BilinForm ℝ A :=
  LinearMap.mk₂ ℝ (fun x y => ∑ j, b.equivFun x j * b.equivFun y j)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])

def PositiveMetric (G : LinearMap.BilinForm ℝ A) : Prop :=
  (∀ x y, G x y = G y x) ∧ ∀ x : A, x ≠ 0 → 0 < G x x

theorem euclidPositive {J : Type*} [Fintype J] (b : Module.Basis J ℝ A) :
    PositiveMetric (euclid b) := by
  constructor
  · intro x y
    simp [euclid, mul_comm]
  · intro x h
    have ne : b.equivFun x ≠ 0 := (map_ne_zero_iff _ b.equivFun.injective).mpr h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (f := fun i => b.equivFun x i * b.equivFun x i)
      (fun i _ => mul_self_nonneg _) ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩

def average (G : LinearMap.BilinForm ℝ A) (L : Module.End ℝ A) (c : ℝ) :
    LinearMap.BilinForm ℝ A := G + |c|⁻¹ • G.comp L L

theorem averageValue (G : LinearMap.BilinForm ℝ A) (L : Module.End ℝ A) (c : ℝ) (x y : A) :
    average G L c x y = G x y + |c|⁻¹ * G (L x) (L y) := rfl

theorem averagePositive {G : LinearMap.BilinForm ℝ A} (h : PositiveMetric G)
    (L : Module.End ℝ A) (c : ℝ) : PositiveMetric (average G L c) := by
  constructor
  · intro x y
    rw [averageValue, averageValue, h.1 x y, h.1 (L x)]
  · intro x hx
    rw [averageValue]
    refine add_pos_of_pos_of_nonneg (h.2 x hx) (mul_nonneg (by positivity) ?_)
    by_cases e : L x = 0
    · simp [e]
    exact (h.2 _ e).le

def signsCommute (F G : Module.End ℝ A) : Prop :=
  (∀ x, F (G x) = G (F x)) ∨ (∀ x, F (G x) = -G (F x))

theorem averageAll [FiniteDimensional ℝ A] (L : I → Module.End ℝ A) (c : I → ℝ)
    (hsq : ∀ i x, L i (L i x) = c i • x) (nz : ∀ i, c i ≠ 0)
    (comm : ∀ i j, signsCommute (L i) (L j)) (s : Finset I) :
    ∃ G : LinearMap.BilinForm ℝ A, PositiveMetric G ∧
      ∀ i ∈ s, ∀ x y, G (L i x) (L i y) = |c i| * G x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, euclidPositive (Module.finBasis ℝ A), by simp⟩
  | @insert i s _ ih =>
    obtain ⟨G,hG,ih⟩ := ih
    refine ⟨_,averagePositive hG (L i) (c i),?_⟩
    intro j hj x y
    rw [averageValue, averageValue]
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [hsq, hsq, map_smul G, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
        mul_add, ← mul_assoc |c j|, mul_inv_cancel₀ (abs_ne_zero.mpr (nz _)), one_mul, add_comm]
      congr 1
      rw [← mul_assoc (c j), ← sq, ← sq_abs, sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀
        (abs_ne_zero.mpr (nz _)), one_mul]
    · rw [ih j h, mul_add]
      rcases comm i j with e | e
      · rw [e,e,ih j h]; ring
      · rw [e,e,map_neg G,LinearMap.neg_apply,map_neg,neg_neg,ih j h]; ring

theorem signedAdjoint {G : LinearMap.BilinForm ℝ A} {L : Module.End ℝ A} {c : ℝ}
    (sq : ∀ x, L (L x) = c • x) (nz : c ≠ 0) (sim : ∀ x y, G (L x) (L y) = |c| * G x y)
    (x y : A) : G (L x) y = (|c| / c) * G x (L y) := by
  have h := sim x (L y)
  rw [sq, map_smul, smul_eq_mul] at h
  field_simp
  rwa [mul_comm _ c]

end KugaSatakeCliffordLifting
