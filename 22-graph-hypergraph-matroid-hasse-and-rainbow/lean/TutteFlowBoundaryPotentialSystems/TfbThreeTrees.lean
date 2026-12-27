import TutteFlowBoundaryPotentialSystems.TfbRootRound
import TutteFlowBoundaryPotentialSystems.TfbForest
import TutteFlowBoundaryPotentialSystems.TfbSmallLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Rounding

variable {V E : Type} [DecidableEq V]

/-- Edge-by-vertex incidence, with the column of the root removed. -/
noncomputable def reduced (G : Network V E) (r : V) : Matrix E {v // v ≠ r} ℝ :=
  Matrix.of fun e v =>
    (if G.src e = v.val then 1 else 0) - (if G.tgt e = v.val then 1 else 0)

theorem reduced_int (G : Network V E) (r : V) (e : E) (i : {v // v ≠ r}) :
    ∃ z : ℤ, reduced G r e i = (z : ℝ) := by
  refine ⟨(if G.src e = i.val then 1 else 0) - (if G.tgt e = i.val then 1 else 0), ?_⟩
  simp [reduced]

theorem reduced_net [Fintype E] (G : Network V E) (r : V) (f : E → ℝ)
    (v : {v // v ≠ r}) :
    (reduced G r).transpose.mulVec f v = boundary G f v := by
  rw [Matrix.mulVec_apply, boundary_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  change reduced G r e v * f e = _
  simp [reduced, sub_mul]

variable [Fintype V]

/-- The nullspace of the reduced incidence on a connected edge set is
zero. A tree gives a square minor, so that minor is nonsingular. -/
theorem reduced_det (G : Network V E) (r : V) (A : Finset E) (ha : Packing.Spans G A)
    (τ : {v // v ≠ r} ≃ A) :
    ((reduced G r).submatrix (fun i => (τ i).val) id).det ≠ 0 := by
  intro zero
  obtain ⟨x,ne,hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  let y := fun v : V => ∑ i : {v // v ≠ r}, if v = i.val then x i else 0
  have yr : y r = 0 := by
    refine Finset.sum_eq_zero fun i _ => ite_eq_right (Ne.symm i.property)
  have yi (i : {v // v ≠ r}) : y i = x i := by
    unfold y
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj
      exact ite_eq_right (fun eq => hj (Subtype.ext eq.symm))
  have edge_zero (e : E) (he : e ∈ A) : y (G.src e) = y (G.tgt e) := by
    let i := τ.symm ⟨e,he⟩
    have row : (τ i).val = e := congrArg Subtype.val (τ.apply_symm_apply ⟨e,he⟩)
    have diff := congrFun hx i
    rw [Matrix.mulVec_apply,Pi.zero_apply] at diff
    apply sub_eq_zero.mp
    unfold y
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) diff
    intro j _
    change _ = reduced G r (τ i).val j * x j
    simp [row, reduced, sub_mul]
  apply ne
  funext i
  by_contra nz
  have diff : y i ≠ 0 := by rwa [yi]
  obtain ⟨e,he,cross⟩ := ha {v | y v = 0} ⟨r,yr⟩ ⟨i,diff⟩
  apply cross
  change y (G.src e) = 0 ↔ y (G.tgt e) = 0
  rw [edge_zero e he]

theorem tree_rows (G : Network V E) (r : V) (n : ℕ) (h : TreePack G.src G.tgt n) :
    ∃ T : Fin n → {v // v ≠ r} → E,
      Function.Injective (fun p : Fin n × {v // v ≠ r} => T p.1 p.2) ∧
      ∀ i, ((reduced G r).submatrix (T i) id).det ≠ 0 := by
  obtain ⟨F,dis,sp⟩ := h
  have size (i : Fin n) : Fintype.card {v // v ≠ r} = Fintype.card (F i) := by
    rw [Fintype.card_subtype_compl (fun x => x = r), Fintype.card_subtype_eq,
      Fintype.card_coe, ← (sp i).1]
    omega
  let τ := fun i => Fintype.equivOfCardEq (size i)
  refine ⟨fun i j => (τ i j).val, ?_, fun i => reduced_det G r (F i) (sp i).2 (τ i)⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  change (τ i u).val = (τ j v).val at eq
  have ij : i = j := by
    by_contra ne
    exact Finset.disjoint_left.mp (dis i j ne) (τ i u).property (eq.symm ▸ (τ j v).property)
  subst j
  exact Prod.ext rfl ((τ i).injective (Subtype.ext eq))

end Rounding

/-- Three edge-disjoint spanning trees suffice for every balanced boundary
modulo three. The argument permits loops and parallel edges. -/
theorem three_group {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (h : TreePack G.src G.tgt 3) : GroupConnected G (ZMod 3) := by
  classical
  rcases isEmpty_or_nonempty V with empty | ne
  · intro b _
    exact ⟨0, fun e => empty.elim (G.src e), funext fun v => empty.elim v⟩
  obtain ⟨r⟩ := ne
  obtain ⟨T,inj,nonsing⟩ := Rounding.tree_rows G r 3 h
  apply Rounding.orient_lift G r
  intro b
  obtain ⟨f,z,hf,eq⟩ := small_lift _ T inj nonsing (Rounding.reduced_int G r) b
  exact ⟨f,z,hf,fun v => (Rounding.reduced_net G r f v).symm.trans (congrFun eq v)⟩

end Tfb
