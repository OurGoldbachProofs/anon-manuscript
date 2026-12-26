import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV6.SplitGeometry

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- A row meeting two columns. The cap is on the actual common part
of the columns in the strict image. -/
theorem two_columns (R P Q : Submodule K X) :
    Module.finrank K (R ⊓ P : Submodule K X) +
      Module.finrank K (R ⊓ Q : Submodule K X) ≤
      Module.finrank K R + Module.finrank K (P ⊓ Q : Submodule K X) := by
  let A := R ⊓ P
  let B := R ⊓ Q
  have h := Submodule.finrank_mono (show A ⊔ B ≤ R from sup_le inf_le_left inf_le_left)
  have d := Submodule.finrank_mono (show A ⊓ B ≤ P ⊓ Q from
    inf_le_inf (inf_le_right : A ≤ P) (inf_le_right : B ≤ Q))
  have p := A.finrank_sup_add_finrank_inf_eq B
  change Module.finrank K A + Module.finrank K B ≤ _
  omega

/-- An incidence of a one-dimensional row is an inclusion. -/
theorem line_le (L P : Submodule K X) (one : Module.finrank K L = 1)
    (hit : 1 ≤ Module.finrank K (L ⊓ P : Submodule K X)) : L ≤ P := by
  have h : (L ⊓ P : Submodule K X) ≤ L := inf_le_left
  have lo := Submodule.finrank_mono h
  have eq := Submodule.eq_of_le_of_finrank_eq h (by omega)
  exact le_trans (le_of_eq eq.symm) inf_le_right

/-- A matched leaf is also in the common centre. -/
theorem matched_leaf (L R P Q : Submodule K X)
    (one : Module.finrank K L = 1)
    (a : 1 ≤ Module.finrank K (L ⊓ R : Submodule K X))
    (b : 1 ≤ Module.finrank K (L ⊓ Q : Submodule K X))
    (two : Module.finrank K P = 2) (two' : Module.finrank K Q = 2)
    (meet : 2 ≤ Module.finrank K (P ⊓ Q : Submodule K X)) :
    L ≤ (L ⊓ P) ⊓ (R ⊓ Q) := by
  have sub : (P ⊓ Q : Submodule K X) ≤ Q := inf_le_right
  have le := Submodule.finrank_mono sub
  have eq := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  have q : Q ≤ P := le_trans (le_of_eq eq.symm) inf_le_left
  have p : P ≤ Q := le_of_eq (Submodule.eq_of_le_of_finrank_eq q (by omega)).symm
  exact le_inf (le_inf le_rfl ((line_le L Q one b).trans q))
    (le_inf (line_le L R one a) (((line_le L Q one b).trans q).trans p))

/-- Transpose the constant-output test. Once two independent inputs are
matched, the off-diagonal map vanishes on the whole strict space. -/
theorem two_directions {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (D : V →ₗ[K] W)
    (U T : Submodule K V) (span : U ⊔ T = ⊤)
    (test : W → Prop) (row : ∀ A : Submodule K V, A = U ∨ A = T →
      (∃ u ∈ A, u ≠ 0 ∧ test (D u)) → A ≤ LinearMap.ker D)
    (a : ∃ u ∈ U, u ≠ 0 ∧ test (D u))
    (b : ∃ u ∈ T, u ≠ 0 ∧ test (D u)) : ∀ v, D v = 0 := by
  have h : U ⊔ T ≤ LinearMap.ker D := sup_le (row U (.inl rfl) a) (row T (.inr rfl) b)
  rw [span] at h
  exact fun v => h (show v ∈ (⊤ : Submodule K V) from trivial)

omit [FiniteDimensional K X] in
/-- Two hits along distinct lines of a plane force a quadratic refinement
to vanish identically on it when its polar form vanishes there. -/
theorem singular_plane (P : Submodule K X) (q : X → K)
    (add : ∀ x ∈ P, ∀ y ∈ P, q (x+y) = q x + q y)
    (hom : ∀ a : K, ∀ x ∈ P, q (a • x) = a^2 * q x)
    (u v : X) (hu : u ∈ P) (hv : v ∈ P) (qu : q u = 0) (qv : q v = 0)
    (gen : ∀ x ∈ P, ∃ a b : K, x = a • u + b • v) :
    ∀ x ∈ P, q x = 0 := by
  intro x hx
  obtain ⟨a,b,rfl⟩ := gen x hx
  rw [add _ (P.smul_mem a hu) _ (P.smul_mem b hv), hom _ _ hu, hom _ _ hv, qu, qv]
  simp

/-- A mixed line fixes a unique product in the real grid. -/
theorem fixed_corner {A B : Type} (u : A → Prop) (v : B → Prop)
    (hu : ∀ x y, u x → u y → x = y) (hv : ∀ x y, v x → v y → x = y)
    (p q : A × B) (hp : u p.1 ∧ v p.2) (hq : u q.1 ∧ v q.2) :
    p = q := Prod.ext (hu _ _ hp.1 hq.1) (hv _ _ hp.2 hq.2)

/-- Remaining sets of transverse projections after the second
specialisation, indexed by bits zero through fifteen. -/
def spectra : List Nat := [65352,65499,65481,46920,61248,64776,13896,42816,32328,46344,61377,64905]

theorem missing_projection : ∀ x ∈ spectra, x.testBit 2 = false := by decide +kernel

theorem filtered_bound {G Z : Type} (good cost : Nat) (allowed : G → Prop)
    (survives : G → Z → Prop) (flags : G → Z → Nat)
    (base : 48 ≤ good + cost)
    (first : 21 ≤ cost → ∃ g : G, allowed g)
    (projections : ∀ g, allowed g → ∀ p : Nat, p < 16 →
      ∃ z : Z, survives g z ∧ (flags g z).testBit p = true)
    (second : ∀ g, allowed g → ∀ z, survives g z → good < 28 → flags g z ∈ spectra) :
    28 ≤ good := by
  by_contra! h
  obtain ⟨g,hg⟩ := first (by omega)
  obtain ⟨z,hz,t⟩ := projections g hg 2 (by decide)
  have f := missing_projection _ (second g hg z hz h)
  rw [f] at t
  cases t

end NumberFieldTwoTorsionV6.SplitGeometry
