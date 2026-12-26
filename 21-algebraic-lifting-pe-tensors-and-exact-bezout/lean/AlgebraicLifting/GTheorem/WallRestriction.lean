import AlgebraicLifting.GTheorem.CircuitRank

/-! Origin at a circuit vertex. Only the unaffected facets occur with positive weight, so their ordinary primitive relations suffice. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise

structure FacePair where
  n : ℕ
  m : ℕ
  B : Form n
  symmetric : B.IsSymm
  L : E m →ₗ[ℝ] E n
  topKernel : Submodule ℝ (E n)
  vanish : ∀ x ∈ topKernel, B x x = 0

def FacePair.levels (A : FacePair) : Levels A.n A.m :=
  (diagonal A.B, (diagonal A.B).comp A.L)

def FacePair.primitive (A : FacePair) (x : E A.n) :=
  ∀ y, A.B x (A.L y) = 0

def FacePair.sign (A : FacePair) :=
  ∀ x, A.primitive x → x ∉ A.topKernel → 0 < A.B x x

theorem FacePair.of_matched (A : FacePair) (h : Matched A.levels)
    (hr : (diagonal A.B).radical = A.topKernel) : A.sign := by
  intro x hx hn
  apply primitive_of_index (Q := (diagonal A.B).comp A.L) A.symmetric A.L (fun _ => rfl) h hx
  intro hz
  apply hn
  rw [← hr,mem_radical_iff']
  refine ⟨hz _,fun y => ?_⟩
  change A.B (x+y) (x+y) = A.B y y
  rw [map_add A.B,LinearMap.add_apply,hz,zero_add,map_add,A.symmetric.eq y x,hz,zero_add]

abbrev Faces := ℕ → FacePair → Prop
variable {n d : ℕ} {D : Faces} {Q : SquareForm n} {K : Submodule ℝ (E n)}

/-- The hypotheses are identities in full rows, including the
restriction of a support multiple. The sign on a lower level can be
reversed uniformly by changing the scalar in the expansion. -/
def Restricts (D : Faces) (d : ℕ) (Q : SquareForm n) (K : Submodule ℝ (E n)) :=
  K ≤ Q.radical ∧
  ∃ (u : ℕ) (ρ : Type) (_ : Fintype ρ) (Z : Finset ρ)
    (T : Submodule ℝ (ρ → ℝ)) (F : E n →ₗ[ℝ] Tests u ρ)
    (A : ρ → FacePair) (R : ∀ i, E n →ₗ[ℝ] E (A i).n) (w : ρ → ℝ) (c : ℝ),
    K = LinearMap.ker F ∧
    (∀ x, Missing Z T (F x)) ∧
    (∀ x, ∀ t ∈ T, ∀ W j, F x (update W j t) = 0) ∧
    (∀ i ∉ Z, 0 < w i ∧ (∃ m < d, D m (A i)) ∧
      (∀ x ∈ Q.radical, (A i).primitive (R i x)) ∧
      (∀ x, R i x ∈ (A i).topKernel → ∀ W j, F x (update W j (ray i)) = 0)) ∧
    ∀ x, ∑ i ∈ Zᶜ, w i * (A i).B (R i x) (R i x) = c * Q x

theorem Restricts.radical (h : Restricts D d Q K)
    (ih : ∀ m < d, ∀ A, D m A → A.sign) : Q.radical = K := by
  obtain ⟨hk,u,ρ,inst,Z,T,F,A,R,w,c,hF,hm,ht,hr,hs⟩ := h
  refine le_antisymm ?_ hk
  intro x hx
  have h₀ := hs x
  rw [(mem_radical_iff'.mp hx).1,mul_zero] at h₀
  have pos (i : ρ) (hi : i ∉ Z) (hne : R i x ∉ (A i).topKernel) :
      0 < w i * (A i).B (R i x) (R i x) := by
    obtain ⟨hw,⟨m,hmd,ha⟩,hp,_⟩ := hr i hi
    exact mul_pos hw (ih m hmd _ ha _ (hp x hx) hne)
  have nonneg (i : ρ) (hi : i ∈ Zᶜ) :
      0 ≤ w i * (A i).B (R i x) (R i x) := by
    by_cases he : R i x ∈ (A i).topKernel
    · rw [(A i).vanish _ he,mul_zero]
    exact (pos i (mem_compl.mp hi) he).le
  rw [hF,LinearMap.mem_ker]
  refine supported_zero (ht x) ?_ (hm x)
  intro i hi
  apply (hr i hi).2.2.2 x
  by_contra hne
  exact (pos i hi hne).ne' ((sum_eq_zero_iff_of_nonneg nonneg).mp h₀ i (mem_compl.mpr hi))

end AlgebraicLifting.GTheorem.McMullen
