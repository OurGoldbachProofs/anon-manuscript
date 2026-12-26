import TwistCompatibility.Genus2.Minors.CombinedBasis

noncomputable section
namespace TwistCompatibility.Genus2.Minors.Combined
open Module Submodule LinearMap Greedy TwistCompatibility.Genus2.Dyadic Dyadic.Factors
open scoped Matrix
local notation "𝔹" => ZMod 2

abbrev Ambient (V σ : Type) := V × Triple V × (σ → V × V)

section Ambient
variable {V σ : Type} [AddCommGroup V] [Module 𝔹 V] [Fintype σ]
  (B : LinearMap.BilinForm 𝔹 V) (G : σ → LinearMap.BilinForm 𝔹 (V × V))

def total : LinearMap.BilinForm 𝔹 (Ambient V σ) :=
  LinearMap.mk₂ 𝔹 (fun x y => B x.1 y.1 + pairing B x.2.1 y.2.1 + ∑ i, G i (x.2.2 i) (y.2.2 i))
    (by intros; simp [Finset.sum_add_distrib]; abel)
    (by intros; simp [mul_add, Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib]; abel)
    (by intros; simp [mul_add, Finset.mul_sum])

theorem total_apply (x y : Ambient V σ) :
    total B G x y = B x.1 y.1 + pairing B x.2.1 y.2.1 + ∑ i, G i (x.2.2 i) (y.2.2 i) :=
  rfl

theorem total_symm (alt : B.IsAlt) (sym : ∀ i, (G i).IsSymm) : (total B G).IsSymm := by
  constructor
  intro x y
  rw [total_apply,total_apply,← alt.neg_eq y.1 x.1,
    ← (pairing_alternating alt).neg_eq y.2.1 x.2.1,CharTwo.neg_eq,CharTwo.neg_eq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (sym i).eq _ _)

theorem single_place [DecidableEq σ] (i : σ) (v : V × V) (y : Ambient V σ) :
    total B G (0,0,Pi.single i v) y = G i v (y.2.2 i) := by
  rw [total_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem total_nd (nd : B.Nondegenerate) (alt : B.IsAlt)
    (ndG : ∀ i, (G i).Nondegenerate) (sym : ∀ i, (G i).IsSymm) : (total B G).Nondegenerate := by
  classical
  have h : ∀ y, (∀ x, total B G x y = 0) → y = 0 := by
    intro y hy
    refine Prod.ext (nd.2 _ fun v => ?_) (Prod.ext ((pairing_nondegenerate nd).2 _ fun v => ?_) ?_)
    · simpa [total_apply] using hy (v,0,0)
    · simpa [total_apply] using hy (0,v,0)
    · exact funext fun i => (ndG i).2 _ fun v => (single_place B G i v y).symm.trans (hy _)
  exact ⟨fun x hx => h x fun y => ((total_symm B G alt sym).eq y x).trans (hx _),h⟩

def localSpace (R : Submodule 𝔹 V) (Q : Factors 𝔹 V) (X : σ → Submodule 𝔹 (V × V)) :=
  R.prod (Q.space.prod (Submodule.pi Set.univ X))

omit [Fintype σ] in
theorem localSpace_iff (R : Submodule 𝔹 V) (Q : Factors 𝔹 V) (X : σ → Submodule 𝔹 (V × V))
    (z : Ambient V σ) :
    z ∈ localSpace R Q X ↔ z.1 ∈ R ∧ z.2.1 ∈ Q.space ∧ ∀ i, z.2.2 i ∈ X i := by
  simp [localSpace, Submodule.mem_pi]

theorem local_perp (R : Submodule 𝔹 V) (Q : Factors 𝔹 V)
    (hr : B.orthogonal R = R) (hq : (pairing B).orthogonal Q.space = Q.space)
    (X : σ → Submodule 𝔹 (V × V)) :
    (total B G).orthogonal (localSpace R Q X) =
      localSpace R Q (fun i => (G i).orthogonal (X i)) := by
  classical
  ext y
  rw [LinearMap.BilinForm.mem_orthogonal_iff,localSpace_iff]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rw [← hr]
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro v hv
      simpa [total_apply] using h (v,0,0) (by simp [localSpace_iff,hv])
    · rw [← hq]
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro v hv
      simpa [total_apply] using h (0,v,0) (by simp [localSpace_iff,hv])
    · intro i
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro v hv
      rw [← single_place B G i v y]
      apply h
      rw [localSpace_iff]
      refine ⟨R.zero_mem,Q.space.zero_mem,fun j => ?_⟩
      by_cases hj : j = i
      · subst j; simpa
      · simp [Pi.single_eq_of_ne hj]
  · rintro ⟨hy,hq',hi⟩ x hx
    obtain ⟨hx,hx',hx''⟩ := (localSpace_iff _ _ _ x).mp hx
    rw [← hr] at hy
    rw [← hq] at hq'
    rw [total_apply,LinearMap.BilinForm.mem_orthogonal_iff.mp hy _ hx,
      LinearMap.BilinForm.mem_orthogonal_iff.mp hq' _ hx',zero_add,zero_add]
    exact Finset.sum_eq_zero fun i _ => LinearMap.BilinForm.mem_orthogonal_iff.mp (hi i) _ (hx'' i)

def localization (ρ : Support V σ →ₗ[𝔹] Triple V)
    (π : σ → Support V σ →ₗ[𝔹] V × V) : Support V σ →ₗ[𝔹] Ambient V σ :=
  (LinearMap.fst _ _ _).prod (ρ.prod (LinearMap.pi π))

end Ambient

/-- Fixed places are indexed by ι. They include the chosen high-rank endpoints
and the constant rank-zero places. The remaining places are indexed by Fin k. -/
structure Input (V ι : Type) [AddCommGroup V] [Module 𝔹 V] [FiniteDimensional 𝔹 V] [Fintype ι] where
  g : ℕ
  dim : finrank 𝔹 V = 2*g
  k : ℕ
  B : LinearMap.BilinForm 𝔹 V
  nd : B.Nondegenerate
  alt : B.IsAlt
  G : ι ⊕ Fin k → LinearMap.BilinForm 𝔹 (V × V)
  ndG : ∀ i, (G i).Nondegenerate
  sym : ∀ i, (G i).IsSymm
  R : Submodule 𝔹 V
  realPlane : B.orthogonal R = R
  Q : Factors 𝔹 V
  valid : Valid B Q
  P : ∀ i, Pair (G i)
  fixed : ι → Bool
  hr : ∀ i, (P (.inr i)).rank = 1 ∨ (P (.inr i)).rank = 2
  ρ : Support V (ι ⊕ Fin k) →ₗ[𝔹] Triple V
  π : ι ⊕ Fin k → Support V (ι ⊕ Fin k) →ₗ[𝔹] V × V
  inject : Function.Injective (localization ρ π)
  recip : ∀ x y, B x.1 y.1 + pairing B (ρ x) (ρ y) + ∑ i, G i (π i x) (π i y) = 0

namespace Input
variable {V ι : Type} [AddCommGroup V] [Module 𝔹 V] [FiniteDimensional 𝔹 V] [Fintype ι]
    (D : Input V ι)

def r (i : Fin D.k) := (D.P (.inr i)).rank

def chart (i : Fin D.k) : Chart (D.P (.inr i)) (D.r i) :=
  Classical.choice (chart_exists _ (D.ndG _) (D.sym _))

def points (I : Finset (Fin D.k)) : ι ⊕ Fin D.k → Bool :=
  Sum.elim D.fixed (fun i => decide (i ∈ I))

def common : ι ⊕ Fin D.k → Submodule 𝔹 (V × V) :=
  Sum.elim (fun i => (D.P (.inl i)).L (D.fixed i)) (fun i => (D.P (.inr i)).common)

def forced := localSpace D.R D.Q D.common

def plane := total D.B D.G

def loc := localization D.ρ D.π

def Γ := LinearMap.range D.loc

theorem lagrangian : D.plane.orthogonal D.Γ = D.Γ := by
  have dim : 2 * finrank 𝔹 D.Γ = finrank 𝔹 (Ambient V (ι ⊕ Fin D.k)) := by
    rw [Γ,LinearMap.finrank_range_of_inj (show Function.Injective D.loc from D.inject)]
    simp only [Ambient,Triple,Support,finrank_prod,finrank_pi_fintype,Finset.sum_const,
      Finset.card_univ,smul_eq_mul]
    ring
  have h := dimensionPerp (total_nd _ _ D.nd D.alt D.ndG D.sym) D.Γ
  change finrank 𝔹 D.Γ + finrank 𝔹 (D.plane.orthogonal D.Γ) = _ at h
  apply (Submodule.eq_of_le_of_finrank_eq _ (show finrank 𝔹 D.Γ =
    finrank 𝔹 (D.plane.orthogonal D.Γ) by omega)).symm
  rintro _ ⟨x,rfl⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  rintro _ ⟨y,rfl⟩
  exact D.recip y x

theorem perp_iff (z : Ambient V (ι ⊕ Fin D.k)) :
    z ∈ D.plane.orthogonal D.forced ↔
      z.1 ∈ D.R ∧ z.2.1 ∈ D.Q.space ∧
      (∀ i, z.2.2 (.inl i) ∈ (D.P (.inl i)).L (D.fixed i)) ∧
      (∀ i, z.2.2 (.inr i) ∈ (D.G (.inr i)).orthogonal (D.P (.inr i)).common) := by
  have hq := ((valid_iff D.nd D.alt.isRefl D.dim _).mp D.valid).1
  rw [plane,forced,local_perp _ _ _ _ D.realPlane hq,localSpace_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  simp only [Sum.forall,common,Sum.elim_inl,Sum.elim_inr,endpoint_perp _ (D.ndG _)]

theorem forced_le (I : Finset (Fin D.k)) :
    D.forced ≤ localSpace D.R D.Q (selected D.P (D.points I)) ∧
    localSpace D.R D.Q (selected D.P (D.points I)) ≤ D.plane.orthogonal D.forced := by
  constructor
  · intro z hz
    obtain ⟨hx,hq,h⟩ := (localSpace_iff _ _ _ _).mp hz
    apply (localSpace_iff _ _ _ _).mpr
    refine ⟨hx,hq,?_⟩
    rintro (i|i)
    · exact h (.inl i)
    · exact (D.P (.inr i)).le _ (h (.inr i))
  · intro z hz
    obtain ⟨hx,hq,h⟩ := (localSpace_iff _ _ _ _).mp hz
    refine (D.perp_iff z).mpr ⟨hx,hq,fun i => h (.inl i),fun i => ?_⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro x hx'
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp
      ((D.P (.inr i)).isotropic _ (h (.inr i))) _ ((D.P (.inr i)).le _ hx')

end Input
end TwistCompatibility.Genus2.Minors.Combined
