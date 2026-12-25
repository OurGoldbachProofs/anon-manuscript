import TensorRigidity.PencilPoles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K I m J : Type*} [Field K] [DecidableEq J]

/-- For each tail slot, a common permutation of the positions brings it to
the first slot. We retain only the resulting entry equalities. -/
def Movable (A B : Matrix m (J → m) K) : Prop :=
  ∀ (j : J) (t : J → m) (a : m), ∃ u : J → m, ∀ k,
    A a (Function.update t j k) = A k u ∧ B a (Function.update t j k) = B k u

theorem cross_product (v : (J → m) → K) (f : m → K)
    (h : ∀ j t, ∃ k : K, ∀ a, v (Function.update t j a) = f a * k)
    (s : J → m) (S : Finset J) (t : J → m) (ht : ∀ j ∉ S, t j = s j) :
    v t * ∏ j ∈ S, f (s j) = v s * ∏ j ∈ S, f (t j) := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    rw [show t = s by funext j; exact ht j (Finset.notMem_empty _)]
  | @insert j S hj ih =>
    let u := Function.update t j (s j)
    have hu : ∀ l ∉ S, u l = s l := by
      intro l hl
      by_cases hl' : l = j
      · subst l
        exact Function.update_self _ _ _
      rw [show u l = t l from Function.update_of_ne hl' _ _]
      exact ht l (by simp [hl, hl'])
    have he := ih u hu
    rw [Finset.prod_congr (s₁ := S) (s₂ := S) rfl
      (f := fun l => f (u l)) (g := fun l => f (t l))
      (by intro l hl; rw [show u l = t l from
          Function.update_of_ne (show l ≠ j by intro H; subst l; contradiction) _ _])] at he
    obtain ⟨k, hk⟩ := h j t
    have hcross : v t * f (s j) = v u * f (t j) := by
      have hjt := hk (t j)
      rw [Function.update_eq_self] at hjt
      rw [hjt, show v u = _ from hk (s j)]
      ring
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ← mul_assoc, hcross]
    calc
      _ = f (t j) * (v u * ∏ l ∈ S, f (s l)) := by ring
      _ = _ := by rw [he]; ring

variable [Fintype m]

/-- Double contraction, evaluated by moving the second slot to the front. -/
theorem double_contraction (A B : Matrix m (J → m) K)
    (j : J) (t : J → m) (u : m → J → m)
    (hu : ∀ a k, A a (Function.update t j k) = A k (u a) ∧
      B a (Function.update t j k) = B k (u a))
    (w x : m → K) (z : K) :
    ∑ a, w a * ((x ᵥ* A) (u a) + z * (x ᵥ* B) (u a)) =
      ∑ k, x k * ((w ᵥ* (A + z • B)) (Function.update t j k)) := by
  simp only [vecMul_apply, dotProduct, col_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  rw [(hu a k).1, (hu a k).2]
  ring

theorem mixed_vanish (A B : Matrix m (J → m) K)
    (j : J) (t : J → m) (u : m → J → m)
    (hu : ∀ a k, A a (Function.update t j k) = A k (u a) ∧
      B a (Function.update t j k) = B k (u a))
    (w x : m → K) {z y : K} (hzy : z ≠ y)
    (hw : w ᵥ* (A + z • B) = 0) (hx : x ᵥ* (A + y • B) = 0) :
    ∑ a, w a * (x ᵥ* B) (u a) = 0 := by
  have hz := double_contraction A B j t u hu w x z
  rw [hw] at hz
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hz
  rw [vecMul_add, vecMul_smul] at hx
  have hy : ∑ a, w a * ((x ᵥ* A) (u a) + y * (x ᵥ* B) (u a)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact mul_eq_zero_of_right _ (congrFun hx (u a))
  apply (mul_eq_zero.mp (show (z - y) * ∑ a, w a * (x ᵥ* B) (u a) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hzy)
  rw [← sub_eq_zero.mpr (hz.trans hy.symm), ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring


/-- Formal diagonal cancellation, evaluated on every vector of the ambient
field (for a pencil the ambient field may be the rational function field). -/
def VanishingDiagonal [Fintype J] (B : Matrix m (J → m) K) : Prop :=
  ∀ x : m → K, ∑ t : J → m, (x ᵥ* B) t * ∏ j, x (t j) = 0

theorem pure_tail_zero [Fintype J] (v : (J → m) → K) (w f : m → K)
    (h : ∀ j t, ∃ k : K, ∀ a, v (Function.update t j a) = f a * k)
    (hf : ∑ a, w a * f a = 1)
    (hd : ∑ s : J → m, v s * ∏ j, w (s j) = 0) : v = 0 := by
  have hs : ∑ s : J → m, ∏ j, w (s j) * f (s j) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : J => m) (fun _ a => w a * f a)]
    simp [hf]
  funext t
  calc
    v t = v t * ∑ s : J → m, ∏ j, w (s j) * f (s j) := by rw [hs, mul_one]
    _ = (∑ s : J → m, v s * ∏ j, w (s j)) * ∏ j, f (t j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, mul_left_comm, cross_product v f h s Finset.univ t
        (by simp)]
      ring
    _ = 0 := by rw [hd, zero_mul]

variable [Fintype I]

theorem one_pole_pure (A B : Matrix m (J → m) K) (hm : Movable A B)
    (c : I → K) (hc : Function.Injective c) (w : I → m → K)
    (hw : ∀ i, w i ᵥ* (A + c i • B) = 0)
    (b : Basis I K B.vecMulLinear.range) (hb : ∀ i, (b i : (J → m) → K) = w i ᵥ* B)
    (i : I) : ∃ f : m → K, (∑ a, w i a * f a = 1) ∧
      ∀ j t, ∃ k : K, ∀ a, (w i ᵥ* B) (Function.update t j a) = f a * k := by
  classical
  let D := B.vecMulLinear.rangeRestrict
  let L := (b.coord i).comp D
  let e := Pi.basisFun K m
  refine ⟨fun a => L (e a), ?_, ?_⟩
  · have he := congrArg L (e.sum_repr (w i))
    simp only [map_sum, map_smul, smul_eq_mul, e, Pi.basisFun_repr] at he
    rw [show L (w i) = 1 by
      change b.coord i (D (w i)) = 1
      rw [show D (w i) = b i from Subtype.ext (hb i).symm,
        Basis.coord_apply, Basis.repr_self_apply, ite_eq_left rfl]] at he
    exact he
  intro j t
  choose u hu using hm j t
  let F : B.vecMulLinear.range →ₗ[K] K :=
    ∑ a, w i a • ((LinearMap.proj (u a)).comp B.vecMulLinear.range.subtype)
  have hF (r : B.vecMulLinear.range) : F r = ∑ a, w i a * r.val (u a) := by
    simp [F, LinearMap.sum_apply]
  have hz (l : I) (hl : l ≠ i) : F (b l) = 0 := by
    rw [hF]
    simp_rw [hb]
    exact mixed_vanish A B j t u hu (w i) (w l) (hc.ne (Ne.symm hl)) (hw i) (hw l)
  refine ⟨F (b i), ?_⟩
  intro a
  calc
    _ = F (D (e a)) := by
      rw [hF]
      change _ = ∑ k, w i k * ((Pi.basisFun K m) a ᵥ* B) (u k)
      rw [Pi.basisFun_apply, single_vecMul, one_smul, vecMul_apply]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (w i k * ·) (hu k a).2
    _ = ∑ l, (b.repr (D (e a))) l * F (b l) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using
        (congrArg F (b.sum_repr (D (e a)))).symm
    _ = _ := Fintype.sum_eq_single i (by intro l hl; rw [hz l hl, mul_zero])

/-- Every finite set of at least update-rank many distinct values contains
a specialization attaining at least the rank at any given ambient point. -/
theorem attain_rank [Fintype J] [Nonempty I] (A B : Matrix m (J → m) K)
    (hm : Movable A B) (hd : VanishingDiagonal B)
    (c : I → K) (hc : Function.Injective c)
    (h : B.rank ≤ Fintype.card I) (z : K) :
    ∃ i, (A + z • B).rank ≤ (A + c i • B).rank := by
  by_contra! H
  obtain ⟨w, hw, b, hb⟩ := pole_basis A B z c hc H h
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨f, hf, ht⟩ := one_pole_pure A B hm c hc w hw b hb i
  exact b.ne_zero i (Subtype.ext ((hb i).trans
    (pure_tail_zero (w i ᵥ* B) (w i) f ht hf (hd _))))

end TensorRigidity.Pencil
