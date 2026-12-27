import AlonTarsiAndRotaBasisSystems.AtrDriskoPivot

/-!
# Simultaneous triangularization of the marked projections

When all evaluations `f i (d j)` equal one, each projector
`x ↦ f i x • d i` acts as the same coordinate projection on the
associated graded space. The three weights correspond to the common
kernel, the marked direction, and the remaining coordinates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {m : ℕ} {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem split_basis (φ : V →ₗ[K] K) (d : V) (h : φ d = 1)
    (F : Module.Basis (Fin m) K ↥(LinearMap.ker φ)) :
    ∃ E : Module.Basis (Fin (m + 1)) K V, E 0 = d ∧
      (∀ k : Fin m, E k.succ = F k) ∧ E.coord 0 = φ ∧
      ∀ k : Fin m, E.coord k.succ = (F.coord k).comp (project φ d h) := by
  have hi (c : K) (x : V) (hx : x ∈ LinearMap.ker φ) (he : c • d + x = 0) : c = 0 := by
    have hh := congrArg φ he
    rw [map_add, map_smul, h, LinearMap.mem_ker.mp hx, smul_eq_mul, mul_one, add_zero,
      map_zero] at hh
    exact hh
  have hs (z : V) : ∃ c : K, z + c • d ∈ LinearMap.ker φ :=
    ⟨-(φ z), by rw [LinearMap.mem_ker, map_add, map_smul, h, smul_eq_mul, mul_one,
      add_neg_cancel]⟩
  let E := Module.Basis.mkFinCons d F hi hs
  have h0 : E 0 = d := by simp only [E, Module.Basis.coe_mkFinCons, Fin.cons_zero]
  have hk (k : Fin m) : E k.succ = F k := by
    simp only [E, Module.Basis.coe_mkFinCons, Fin.cons_succ, Function.comp_apply]
  refine ⟨E,h0,hk, ?_, fun k => ?_⟩
  · apply E.ext
    refine Fin.cases ?_ (fun l => ?_)
    · rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, h0, h]
    · rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_right (Fin.succ_ne_zero l),
        hk, LinearMap.mem_ker.mp (F l).property]
  · apply E.ext
    refine Fin.cases ?_ (fun l => ?_)
    · rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply,
        ite_eq_right (Fin.succ_ne_zero k).symm, h0, LinearMap.comp_apply, project_self, map_zero]
    · have hp : project φ d h (F l) = F l := by
        apply Subtype.ext
        rw [project_apply, LinearMap.mem_ker.mp (F l).property, zero_smul, sub_zero]
      rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hk, LinearMap.comp_apply, hp,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      simp

/-- Omit the projector on row zero. All other rows are marked in distinct columns. -/
def markedOperators (f : Fin (m + 1) → V →ₗ[K] K) (d : Fin (m + 1) → V)
    (e : Fin (m + 1) × Fin (m + 1)) : V →ₗ[K] V :=
  if e.2 = 0 ∧ e.1 ≠ 0 then (f e.1).smulRight (d e.1) else LinearMap.id

theorem projectors [FiniteDimensional K V] (hV : Module.finrank K V = m + 1)
    (f : Fin (m + 1) → V →ₗ[K] K) (d : Fin (m + 1) → V) (hd : ∀ i j, f i (d j) = 1) :
    ∃ E : Module.Basis (Fin (m + 1)) K V, ∃ w : Fin (m + 1) → ℕ,
      Pivot (fun e => LinearMap.toMatrix E E (markedOperators f d e)) w := by
  classical
  let Y := LinearMap.ker (f 0)
  let U : Submodule K Y := ⨅ i, LinearMap.ker ((f i).comp Y.subtype)
  let Q := project (f 0) (d 0) (hd 0 0)
  have hu (i : Fin (m + 1)) : Q (d i) ∈ U := by
    apply (Submodule.mem_iInf _).mpr
    intro j
    change f j (Q (d i)) = 0
    rw [project_apply, hd, one_smul, map_sub, hd, hd, sub_self]
  obtain ⟨F, hF⟩ := adapted (kernel_dim hV (f 0) (d 0) (hd 0 0)) U
  obtain ⟨E, h0, hs, hf, hq⟩ := split_basis (f 0) (d 0) (hd 0 0) F
  let w : Fin (m + 1) → ℕ := Fin.cons 1 (fun k => if F k ∈ U then 0 else 2)
  have h₁ (a i : Fin (m + 1)) (ha : E.repr (d i) a ≠ 0) :
      (a = 0 ∧ w a = 1) ∨ w a = 0 := by
    refine Fin.cases (motive := fun z => E.repr (d i) z ≠ 0 →
      (z = 0 ∧ w z = 1) ∨ w z = 0) (fun _ => Or.inl ⟨rfl,rfl⟩) ?_ a ha
    intro k hk
    right
    have hh : F k ∈ U := (hF k k le_rfl).resolve_right fun h => hk (by
      rw [← Module.Basis.coord_apply, hq, LinearMap.comp_apply, Module.Basis.coord_apply]
      exact h _ (hu i))
    simp only [w, Fin.cons_succ, ite_eq_left hh]
  have h₂ (b i : Fin (m + 1)) (hb : f i (E b) ≠ 0) :
      (b = 0 ∧ w b = 1) ∨ w b = 2 := by
    refine Fin.cases (motive := fun z => f i (E z) ≠ 0 →
      (z = 0 ∧ w z = 1) ∨ w z = 2) (fun _ => Or.inl ⟨rfl,rfl⟩) ?_ b hb
    intro k hk
    right
    have hh : F k ∉ U := fun h => hk (by
      rw [hs]
      exact (Submodule.mem_iInf _).mp h i)
    simp only [w, Fin.cons_succ, ite_eq_right hh]
  have hx (i a b : Fin (m + 1)) :
      LinearMap.toMatrix E E ((f i).smulRight (d i)) a b =
        f i (E b) * E.repr (d i) a := by
    rw [LinearMap.toMatrix_apply, LinearMap.smulRight_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
  refine ⟨E,w,?_,?_,?_,?_⟩
  · intro e a b he
    dsimp only at he
    by_cases h : e.2 = 0 ∧ e.1 ≠ 0
    · rw [markedOperators, ite_eq_left h, hx] at he
      rcases h₁ _ _ (right_ne_zero_of_mul he) with ⟨ha,hwa⟩ | hwa <;>
        rcases h₂ _ _ (left_ne_zero_of_mul he) with ⟨hb,hwb⟩ | hwb
      · exact Or.inl (ha.trans hb.symm)
      all_goals exact Or.inr (by rw [hwa, hwb]; decide)
    · left
      simpa [markedOperators, h, LinearMap.toMatrix_apply, Finsupp.single_apply,
        eq_comm] using he
  · intro j k a hk
    simp [markedOperators, hk, LinearMap.toMatrix_apply]
  · intro j
    dsimp only
    by_cases hj : j = 0
    · simp [markedOperators, hj, LinearMap.toMatrix_apply]
    · rw [markedOperators, ite_eq_left ⟨rfl,hj⟩, hx, h0, hd, ← Module.Basis.coord_apply, hf,
        hd, one_mul]
  · intro j a hj ha
    dsimp only
    rw [markedOperators, ite_eq_left ⟨rfl,hj⟩, hx]
    by_contra he
    have hwa := (h₁ _ _ (right_ne_zero_of_mul he)).resolve_left fun h => ha h.1
    have hwb := (h₂ _ _ (left_ne_zero_of_mul he)).resolve_left fun h => ha h.1
    exact (show 0 ≠ 2 by decide) (hwa.symm.trans hwb)

end

end Atr.Drisko
