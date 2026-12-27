module

public import EffectiveMordellWeilBSD.Lattice
public import EffectiveMordellWeilBSD.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

/-- A triangular system in orthogonal coordinates. At each level the
diagonal generates the image of the integral flag quotient. -/
structure Primitive {G : Type*} [AddCommGroup G] {r : ℕ}
    (b : Fin r → G) (c : G →ₗ[ℤ] (Fin r → ℝ)) : Prop where
  faithful : Function.Injective c
  zeroAbove : ∀ i j, i < j → c (b i) j = 0
  diag : ∀ i, c (b i) i ≠ 0
  generate : ∀ i x, (∀ j, i < j → c x j = 0) →
    ∃ a : ℤ, c x i = a * c (b i) i

theorem primitiveSpan {G : Type*} [AddCommGroup G] {r : ℕ}
    {b : Fin r → G} {c : G →ₗ[ℤ] (Fin r → ℝ)} (p : Primitive b c) :
    Submodule.span ℤ (Set.range b) = ⊤ := by
  have aux : ∀ k : ℕ, k ≤ r → ∀ x, (∀ j : Fin r, k ≤ j.val → c x j = 0) →
      x ∈ Submodule.span ℤ (Set.range b) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have he : x = 0 := p.faithful (by ext i; simpa using hx i (Nat.zero_le _))
      rw [he]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro hk x hx
      let i : Fin r := ⟨k,hk⟩
      obtain ⟨a,ha⟩ := p.generate i x (fun j h => hx j h)
      have he : x-a • b i ∈ Submodule.span ℤ (Set.range b) := by
        apply ih (by omega)
        intro j hj
        rcases (show i ≤ j from hj).eq_or_lt with h|h
        · subst j; simp [ha]
        simp [hx j h,p.zeroAbove i j h]
      have hb : a • b i ∈ Submodule.span ℤ (Set.range b) :=
        Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))
      simpa using Submodule.add_mem _ he hb
  exact top_unique fun x _ => aux r le_rfl x fun j hj => (Nat.not_le_of_gt j.isLt hj).elim

theorem primitiveIndependent {G : Type*} [AddCommGroup G] {r : ℕ}
    {b : Fin r → G} {c : G →ₗ[ℤ] (Fin r → ℝ)} (p : Primitive b c) :
    LinearIndependent ℤ b := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  by_contra h
  let S := Finset.univ.filter (fun j => a j ≠ 0)
  have ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let k := S.max' ne
  have hk : a k ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have H := congrFun (congrArg c ha) k
  simp only [map_sum,map_smul,map_zero,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at H
  simp only [zsmul_eq_mul] at H
  rw [Finset.sum_eq_single k] at H
  · exact mul_ne_zero (by exact_mod_cast hk : (a k:ℝ) ≠ 0) (p.diag k) H
  · intro j hj hne
    by_cases hz : a j = 0
    · simp [hz]
    have hjk : j ≤ k := Finset.le_max' S j (Finset.mem_filter.mpr ⟨hj,hz⟩)
    rw [p.zeroAbove j k (lt_of_le_of_ne hjk hne),mul_zero]
  · simp

theorem integralBasis {G : Type*} [AddCommGroup G] {r : ℕ}
    {b : Fin r → G} {c : G →ₗ[ℤ] (Fin r → ℝ)} (p : Primitive b c)
    {q : G → ℝ} {μ : Fin r → ℝ} {D K m : ℝ} (hm : 0 < m)
    (h : ∏ i, μ i ≤ K*D) (lower : ∀ i, m ≤ μ i)
    (step : ∀ j : Fin r, ∃ z : ℝ, ∃ err : Fin j.val → ℝ,
      q (b j) ≤ μ j ∨ q (b j) = z + ∑ i, err i ∧ z ≤ μ j/4 ∧ ∀ i, err i ≤ μ j/4) :
    ∃ B : Module.Basis (Fin r) ℤ G, ∀ j,
      q (B j) ≤ max 1 ((r:ℝ)/4)*(K*D/m^(r-1)) := by
  let B := Module.Basis.mk (primitiveIndependent p) (primitiveSpan p).ge
  refine ⟨B,?_⟩
  have hb : ⇑B = b := Module.Basis.coe_mk _ _
  rw [hb]
  apply basisHeight (q := q ∘ b) h hm lower
  intro j
  obtain ⟨z,err,hj⟩ := step j
  exact reducedStep (hm.le.trans (lower j)) hj

#print axioms primitiveSpan
#print axioms primitiveIndependent
#print axioms integralBasis

end EffectiveMordellWeilBSD
