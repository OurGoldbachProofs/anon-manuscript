import NumberFieldTwoTorsionV6.RankTwo
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV6.ScalarPlane

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

/-- A two-plane seen through a fixed isomorphism. The two parameter
values already span the full four-dimensional summand. -/
theorem span_of_tests [FiniteDimensional K X] (P Q R : Submodule K X)
    (p : Module.finrank K P = 2) (q : Module.finrank K Q = 2)
    (r : Module.finrank K R = 4) (disj : P ⊓ Q = ⊥)
    (u : P ≤ R) (v : Q ≤ R) : P ⊔ Q = R := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le u v)
  have h := P.finrank_sup_add_finrank_inf_eq Q
  rw [disj, finrank_bot] at h
  omega

/-- Every strict hit over three transverse tests forces a full plane
in the local summand. Even two transverse tests give the lower bound. -/
theorem local_plane [FiniteDimensional K X] (M R P Q : Submodule K X)
    (p : P ≤ R) (q : Q ≤ R) (disj : P ⊓ Q = ⊥)
    (cap : Module.finrank K (M ⊓ R : Submodule K X) ≤ 2)
    (a : 1 ≤ Module.finrank K (M ⊓ P : Submodule K X))
    (b : 1 ≤ Module.finrank K (M ⊓ Q : Submodule K X)) :
    Module.finrank K (M ⊓ R : Submodule K X) = 2 := by
  have h := SplitGeometry.two_columns (M ⊓ R) P Q
  rw [inf_assoc, inf_eq_right.mpr p, inf_assoc, inf_eq_right.mpr q, disj, finrank_bot] at h
  omega

/-- Outside the strict support a failure requires equality with a
single two-dimensional real plane. Different reductions rule this out. -/
theorem moving_reduction [FiniteDimensional K X] (P Q L : Submodule K X)
    (p : Module.finrank K P = 2) (q : Module.finrank K Q = 2)
    (l : Module.finrank K L = 2) (diff : P ≠ Q) :
    Module.finrank K (P ⊓ L : Submodule K X) ≤ 1 ∨
    Module.finrank K (Q ⊓ L : Submodule K X) ≤ 1 := by
  have eq : ∀ R : Submodule K X, Module.finrank K R = 2 →
      1 < Module.finrank K (R ⊓ L : Submodule K X) → R = L := by
    intro R hr h
    have le : R ⊓ L ≤ R := inf_le_left
    have le' : R ⊓ L ≤ L := inf_le_right
    have h1 := Submodule.finrank_mono le
    exact (Submodule.eq_of_le_of_finrank_eq le (by omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq le' (by omega))
  by_contra! bad
  exact diff ((eq P p bad.1).trans (eq Q q bad.2).symm)

/-- No path from a source to a forbidden output makes the reachable
set a closed block. The symmetry hypothesis is needed only across the cut. -/
theorem isolated_block {I : Type} (edge : I → I → Prop) (source forbidden : I → Prop)
    (paths : ∀ a b, source a → forbidden b → ¬ Relation.ReflTransGen edge a b)
    (symm : ∀ i j, ¬ forbidden i → ¬ source j → edge j i → edge i j) :
    ∃ block : I → Prop, (∀ i, source i → block i) ∧ (∀ i, block i → ¬ forbidden i) ∧
      (∀ i j, block i → ¬ block j → ¬ edge i j ∧ ¬ edge j i) := by
  let B := fun i => ∃ a, source a ∧ Relation.ReflTransGen edge a i
  have starts : ∀ i, source i → B i := fun i h => ⟨i,h,.refl⟩
  have clean : ∀ i, B i → ¬ forbidden i := by
    rintro i ⟨a,ha,h⟩ f
    exact paths a i ha f h
  refine ⟨B,starts,clean,?_⟩
  intro i j hi hj
  have h : ¬ edge i j := by
    obtain ⟨a,ha,t⟩ := hi
    exact fun e => hj ⟨a,ha,t.tail e⟩
  exact ⟨h, fun e => h (symm i j (clean i hi) (fun s => hj (starts j s)) e)⟩

/-- A cover of all four real signs requires at least four missing signs. -/
theorem three_fibres :
    ∀ a ∈ [7,11,13,14,15], ∀ b ∈ [7,11,13,14,15], ∀ c ∈ [7,11,13,14,15],
      (a : Nat) &&& b &&& c ≠ 0 := by decide +kernel


/-- The support of the strict image contains the free direction and
exactly the correction directions reachable from the nonzero inputs.
The transfer implication comes from row separation in the directed system. -/
theorem reachable_support {I : Type} (Q : Submodule K X) (a : X) (P : I → X)
    (reachable : I → Prop) (ha : a ∈ Q)
    (transfer : ∀ f : X →ₗ[K] K, Q ≤ LinearMap.ker f →
      ∀ i, reachable i → f (P i) = 0)
    (sep : ∀ x ∉ Q, ∃ f : X →ₗ[K] K, Q ≤ LinearMap.ker f ∧ f x ≠ 0)
    (upper : Q ≤ Submodule.span K {a} ⊔ Submodule.span K {x | ∃ i, reachable i ∧ P i = x}) :
    Q = Submodule.span K {a} ⊔ Submodule.span K {x | ∃ i, reachable i ∧ P i = x} := by
  refine le_antisymm upper (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
  · intro x hx
    have eq : x = a := hx
    exact eq.symm ▸ ha
  · rintro _ ⟨i,hi,rfl⟩
    by_contra bad
    obtain ⟨f,hf,hn⟩ := sep (P i) bad
    exact hn (transfer f hf i hi)

/-- Normalizing every correction by one scalar functional splits
off the free line in the rank count. -/
theorem reachable_rank [FiniteDimensional K X]
    (A B : Submodule K X) (f : X →ₗ[K] K)
    (one : Module.finrank K A = 1)
    (injects : ∀ x ∈ A, f x = 0 → x = 0) (zero : B ≤ LinearMap.ker f) :
    Module.finrank K (A ⊔ B : Submodule K X) = 1 + Module.finrank K B := by
  have disj : A ⊓ B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot K).mpr (injects x hx.1 (zero hx.2))
  have h := A.finrank_sup_add_finrank_inf_eq B
  rw [disj, finrank_bot, one, add_zero] at h
  exact h

end NumberFieldTwoTorsionV6.ScalarPlane
