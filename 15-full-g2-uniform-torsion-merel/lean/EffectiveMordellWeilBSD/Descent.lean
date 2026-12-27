module

public import EffectiveMordellWeilBSD.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

/-- The natural logarithm of the size of a Selmer group is bounded
by the free contribution and an error depending only on the variety. -/
theorem selmerCutoff {r k : ℕ} {s B : ℝ} (hk : B < k)
    (h₁ : (k:ℝ)*r ≤ s) (h₂ : s ≤ (k:ℝ)*r + B) :
    (k:ℝ)*r ≤ s ∧ s < (k:ℝ)*(r+1) := by
  exact ⟨h₁, by linarith⟩

theorem rankStop {r b k : ℕ} {s : ℝ} (hb : b ≤ r) (hk : 0 < k)
    (h : (k:ℝ)*r ≤ s) (stop : s < (k:ℝ)*(b+1)) : b = r := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hlt := lt_of_mul_lt_mul_left (h.trans_lt stop) hp.le
  have : r < b+1 := by exact_mod_cast hlt
  omega

theorem searchStops {r : ℕ} {s : ℕ → ℝ} {b : ℕ → ℕ} {B : ℝ}
    (sel : ∀ k, s k ≤ (k:ℝ)*r+B)
    (points : ∃ j, ∀ k, j ≤ k → b k = r) :
    ∃ k : ℕ, 0 < k ∧ s k < (k:ℝ)*(b k+1) := by
  obtain ⟨j,hj⟩ := points
  obtain ⟨m,hm⟩ := exists_nat_gt B
  let k := m+j+1
  refine ⟨k, by unfold k; omega, ?_⟩
  have h : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by unfold k; omega)
  rw [hj k (by unfold k; omega)]
  linarith only [sel k,hm,h]

/-- Full rank on the free lattices is witnessed by a quasi-inverse
whose two composites are multiplication by a nonzero integer. -/
structure Transfer (G U : Type*) [AddCommGroup G] [AddCommGroup U] where
  forward : G →ₗ[ℤ] U
  back : U →ₗ[ℤ] G
  m : ℕ
  pos : 0 < m
  left : ∀ g, back (forward g) = (m:ℤ) • g
  right : ∀ u, forward (back u) = (m:ℤ) • u

theorem indexKilled {G U : Type*} [AddCommGroup G] [AddCommGroup U]
    (φ : Transfer G U) (u : U) :
    (φ.m:ℤ) • u ∈ LinearMap.range φ.forward :=
  ⟨φ.back u, φ.right u⟩

theorem independentImage {G U : Type*} [AddCommGroup G] [AddCommGroup U]
    [Module.IsTorsionFree ℤ G] {r : ℕ} {v : Fin r → G}
    (φ : Transfer G U) (h : LinearIndependent ℤ v) :
    LinearIndependent ℤ (φ.forward ∘ v) := by
  apply h.map'
  rw [LinearMap.ker_eq_bot]
  intro x y he
  have hx := congrArg φ.back he
  rw [φ.left,φ.left] at hx
  exact smul_right_injective G (by exact_mod_cast φ.pos.ne' : (φ.m:ℤ) ≠ 0) hx

theorem factorTransfer {G U : Type*} [AddCommGroup G] [AddCommGroup U]
    {r : ℕ} {q : U → ℝ} {p : G → ℝ} {v : Fin r → G} {B c : ℝ}
    (φ : Transfer G U) (cmp : ∀ x, q (φ.forward x) ≤ c*p x)
    (hc : 0 ≤ c) (small : ∀ i, p (v i) ≤ B) :
    ∀ i, q (φ.forward (v i)) ≤ c*B :=
  fun i => (cmp _).trans (mul_le_mul_of_nonneg_left (small i) hc)

theorem finiteIndexMinimum {G U : Type*} [AddCommGroup G] [AddCommGroup U]
    [Module.IsTorsionFree ℤ G] {r : ℕ} {v : Fin r → G} (φ : Transfer G U)
    {q : U → ℝ} {L M : ℝ}
    (minimum : ∀ w : Fin r → U, LinearIndependent ℤ w → ∃ i, L ≤ q (w i))
    (h : LinearIndependent ℤ v) (bound : ∀ i, q (φ.forward (v i)) ≤ M) :
    L ≤ M := by
  obtain ⟨i,hi⟩ := minimum _ (independentImage φ h)
  exact hi.trans (bound i)

/-- Reduction into a bounded fundamental region suffices for saturation.
The set enumerated by naive height is finite and generates with S. -/
theorem northcottSaturation {G : Type*} [AddCommGroup G] (S : Submodule ℤ G)
    {q h : G → ℝ} {a C M : ℝ} (ha : 0 ≤ a)
    (cmp : ∀ x, h x ≤ a*q x + C)
    (reduce : ∀ x, ∃ y ∈ S, q (x-y) ≤ M)
    (finite : ∀ t, {x | h x ≤ t}.Finite) :
    {x | h x ≤ a*M+C}.Finite ∧ S ⊔ Submodule.span ℤ {x | h x ≤ a*M+C} = ⊤ := by
  refine ⟨finite _,top_unique ?_⟩
  intro x _
  obtain ⟨y,hy,hm⟩ := reduce x
  have hxy : h (x-y) ≤ a*M+C :=
    (cmp _).trans (add_le_add_left (mul_le_mul_of_nonneg_left hm ha) C)
  exact Submodule.mem_sup.mpr
    ⟨y,hy,x-y,Submodule.subset_span hxy,by abel⟩

theorem northcottBasis {G : Type*} [AddCommGroup G] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ G) {q h : G → ℝ} {a C M : ℝ}
    (ha : 0 ≤ a) (cmp : ∀ x, h x ≤ a*q x + C) (bound : ∀ i, q (b i) ≤ M)
    (finite : ∀ t, {x | h x ≤ t}.Finite) :
    ∃ T : Finset G, (∀ i, b i ∈ T) ∧ Submodule.span ℤ (T : Set G) = ⊤ := by
  classical
  let T := (finite (a*M+C)).toFinset
  have ht : ∀ i, b i ∈ T := by
    intro i
    apply ((finite (a*M+C)).mem_toFinset).mpr
    exact (cmp _).trans (add_le_add_left (mul_le_mul_of_nonneg_left (bound i) ha) C)
  refine ⟨T,ht,top_unique ?_⟩
  rw [← b.span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.mpr ht)

#print axioms selmerCutoff
#print axioms rankStop
#print axioms searchStops
#print axioms indexKilled
#print axioms independentImage
#print axioms factorTransfer
#print axioms finiteIndexMinimum
#print axioms northcottSaturation
#print axioms northcottBasis

end EffectiveMordellWeilBSD
