import AlgebraicLifting.Resultants.HomogeneousRegular

/-! Exact degree-D elimination and the common-root criterion using all maximal minors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix MixedVolume Module

variable {K : Type} [Field K] {d : Fin 3 → ℕ} {f : Fin 3 → Form K}

theorem ker_le_koszul (hf : ∀ i, (f i).IsHomogeneous (d i)) (hi : IsIsolatedZero f 0) :
    (fullMatrix d f).mulVecLin.ker ≤ (koszul d f).mulVecLin.range := by
  intro v hv
  rw [LinearMap.mem_ker,mulVecLin_apply] at hv
  have he := fullMatrix_apply hf v
  rw [hv,expandLayer_zero] at he
  obtain ⟨a,b,c,ha,hb,hc,hx,hy,hz⟩ :=
    koszul_solve hf hi (clip_expandLayer _) (clip_expandLayer _) he.symm
  let u : Relations d → K := Sum.elim (fun s => a.coeff s.val)
    (Sum.elim (fun s => b.coeff s.val) (fun s => c.coeff s.val))
  obtain ⟨h₀,h₁,h₂⟩ := koszul_apply hf u
  have ea : expandLayer (u ∘ Sum.inl) = a := (expandLayer_clip _ _ a).trans ha
  have eb : expandLayer (u ∘ Sum.inr ∘ Sum.inl) = b := (expandLayer_clip _ _ b).trans hb
  have ec : expandLayer (u ∘ Sum.inr ∘ Sum.inr) = c := (expandLayer_clip _ _ c).trans hc
  rw [ea,eb,← hx] at h₀
  rw [ea,ec,← hy] at h₁
  rw [eb,ec,← hz] at h₂
  refine ⟨u,?_⟩
  funext i
  rcases i with i|(i|i)
  · exact congrFun (expandLayer_injective h₀) i
  · exact congrFun (expandLayer_injective h₁) i
  · exact congrFun (expandLayer_injective h₂) i

theorem fullMatrix_surjective (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hi : IsIsolatedZero f 0) : Function.Surjective (fullMatrix d f).mulVec := by
  change Function.Surjective (fullMatrix d f).mulVecLin
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have hk := (Submodule.finrank_mono (ker_le_koszul hf hi)).trans
    (koszul d f).mulVecLin.finrank_range_le
  have hr := (fullMatrix d f).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at hk
  rw [finrank_pi, columns_card hd] at hr
  rw [finrank_pi]
  omega

theorem exists_full_minor {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n K} (h : Function.Surjective A.mulVec) :
    ∃ c : m ↪ n, (A.submatrix id c).det ≠ 0 := by
  have hs : A.mulVecLin.range = ⊤ := LinearMap.range_eq_top.mpr h
  rw [range_mulVecLin] at hs
  obtain ⟨ι,g,hg,hspan,hli⟩ := exists_linearIndependent' K A.col
  let _ : Fintype ι := Fintype.ofInjective g hg
  let b := Basis.mk hli (hspan.trans hs).ge
  have hc := finrank_eq_card_basis b
  rw [finrank_pi] at hc
  let e := Fintype.equivOfCardEq hc
  refine ⟨⟨g ∘ e,hg.comp e.injective⟩,?_⟩
  rw [← nonsingular_iff_det_ne_zero, ← linearIndependent_col_iff]
  exact hli.comp _ e.injective

section Elimination
variable {R : Type*} [CommRing R] {F : Fin 3 → Form R}

/-- Every determinant of a square combination of columns annihilates each pure power. -/
theorem eliminate_combinations (hf : ∀ i, (F i).IsHomogeneous (d i))
    (T : Matrix (Cols d) (Rows d) R) (i : Fin 3) :
    C ((fullMatrix d F * T).det) * X i ^ critical d ∈ Ideal.span (Set.range F) := by
  let A := fullMatrix d F * T
  let J := Ideal.span (Set.range F)
  let w : Rows d → R := fun s => (X i ^ critical d : Form R).coeff s.val
  let v := T *ᵥ A.adjugate *ᵥ w
  have he : fullMatrix d F *ᵥ v = A.det • w := by
    dsimp only [v]
    rw [mulVec_mulVec, show fullMatrix d F * T = A from rfl, mulVec_mulVec,
      mul_adjugate, smul_mulVec,one_mulVec]
  have hw : expandLayer (A.det • w) = C A.det * X i ^ critical d := by
    have hp : A.det • w =
        fun s : Rows d => (C A.det * X i ^ critical d : Form R).coeff s.val := by
      funext s
      rw [coeff_C_mul]
      rfl
    rw [hp,expandLayer_clip,clip_hom ((isHomogeneous_X_pow _ _).C_mul _),ite_eq_left (add_zero _)]
  have hm (j : Fin 3) (g : Form R) : F j * g ∈ J :=
    J.mul_mem_right _ (Ideal.subset_span (Set.mem_range_self j))
  change C A.det * X i ^ critical d ∈ J
  rw [← hw,← he,fullMatrix_apply hf]
  exact J.add_mem (hm _ _) (J.add_mem (hm _ _) (hm _ _))

def selector {m n : Type} [DecidableEq n] (c : m → n) : Matrix n m R :=
  Matrix.of fun i j => if i = c j then 1 else 0

theorem mul_selector {m n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (c : m → n) : A * selector (R := R) c = A.submatrix id c := by
  ext i j
  rw [Matrix.mul_apply]
  simp [selector]

theorem eliminate_minor (hf : ∀ i, (F i).IsHomogeneous (d i)) (c : Rows d → Cols d) (i : Fin 3) :
    C ((fullMatrix d F).submatrix id c).det * X i ^ critical d ∈ Ideal.span (Set.range F) := by
  rw [← mul_selector]
  exact eliminate_combinations hf _ _

theorem eliminate_macaulay (hf : ∀ i, (F i).IsHomogeneous (d i)) (i : Fin 3) :
    C (macaulayMatrix d F).det * X i ^ critical d ∈ Ideal.span (Set.range F) :=
  eliminate_minor hf pivot i

end Elimination

theorem vanish_of_elimination {r : K} {D : ℕ}
    (h : ∀ i : Fin 3, C r * X i ^ D ∈ Ideal.span (Set.range f)) (hz : projectiveZero f) :
    r = 0 := by
  obtain ⟨x,hx,hf⟩ := hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hle : Ideal.span (Set.range f) ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hf j
  have he := RingHom.mem_ker.mp (hle (h i))
  rw [map_mul,eval_C,map_pow,eval_X] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hi)

theorem minor_zero (hf : ∀ i, (f i).IsHomogeneous (d i)) (hz : projectiveZero f)
    (c : Rows d → Cols d) : ((fullMatrix d f).submatrix id c).det = 0 :=
  vanish_of_elimination (eliminate_minor hf c) hz

theorem macaulay_zero (hf : ∀ i, (f i).IsHomogeneous (d i)) (hz : projectiveZero f) :
    (macaulayMatrix d f).det = 0 := minor_zero hf hz pivot

theorem all_minors_iff [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (∀ c : Rows d ↪ Cols d, ((fullMatrix d f).submatrix id c).det = 0) ↔ projectiveZero f := by
  refine ⟨fun h => ?_, fun hz c => minor_zero hf hz c⟩
  by_contra hz
  obtain ⟨c,hc⟩ := exists_full_minor (fullMatrix_surjective hd hf (isolated_vertex hd hf hz))
  exact hc (h c)

theorem projective_iff_no_right_inverse [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    projectiveZero f ↔ ¬ ∃ T : Matrix (Cols d) (Rows d) K, fullMatrix d f * T = 1 := by
  constructor
  · rintro hz ⟨T,hT⟩
    have := vanish_of_elimination (eliminate_combinations hf T) hz
    simp [hT] at this
  · intro h
    by_contra hz
    exact h (mulVec_surjective_iff_exists_right_inverse.mp
      (fullMatrix_surjective hd hf (isolated_vertex hd hf hz)))

end AlgebraicLifting.Resultants
