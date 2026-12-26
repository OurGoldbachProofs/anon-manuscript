import AllGenusPrimeTwist.Restriction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Parametrising an arbitrary self-annihilating linear relation, even when
the first projection has a kernel. The common kernel remains in the formula. -/
namespace AllGenusPrimeTwist.Projection
open LinearMap Matrix Module Thin
variable {F E : Type} [Field F] [AddCommGroup E] [Module F E]
variable {m n : ℕ} (X Y : E →ₗ[F] Col F m)

def isotropic : Prop :=
  ∀ a b, dotProduct (Y a) (X b) = dotProduct (Y b) (X a)

def vertical : Prop :=
  ∀ y, (∀ a, dotProduct y (X a) = 0) → ∃ a, X a = 0 ∧ Y a = y

theorem test_eq (v w : Col F n) (h : ∀ u, dotProduct u v = dotProduct u w) :
    v = w := by
  ext i
  simpa using h (Pi.single i 1)

theorem normal (hi : isotropic X Y) (hv : vertical X Y) :
    let d := finrank F (LinearMap.range X)
    ∃ (P : Matrix (Fin m) (Fin d) F) (A : Mat F d) (f : E →ₗ[F] Col F d),
      A.IsSymm ∧ Function.Injective P.mulVec ∧
      (∀ a, P *ᵥ (f a) = X a) ∧
      (∀ z y, (∃ a, f a = z ∧ Y a = y) ↔ Pᵀ *ᵥ y = A *ᵥ z) := by
  classical
  intro d
  let b : LinearMap.range X ≃ₗ[F] Col F d := (finBasis F (LinearMap.range X)).equivFun
  let f := b.toLinearMap.comp X.rangeRestrict
  let P := LinearMap.toMatrix' ((LinearMap.range X).subtype.comp b.symm.toLinearMap)
  have pinj : Function.Injective P.mulVec := by
    intro u v e
    apply b.symm.injective
    apply Subtype.ext
    simp only [P,LinearMap.toMatrix'_mulVec] at e
    exact e
  have px (a) : P *ᵥ (f a) = X a := by simp [P,f]
  have fs : Function.Surjective f :=
    b.surjective.comp (LinearMap.range_eq_top.mp X.range_rangeRestrict)
  obtain ⟨q,hq⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr fs)
  have fq (z) : f (q z) = z := DFunLike.congr_fun hq z
  have pq (z) : P *ᵥ z = X (q z) := by simpa only [fq] using px (q z)
  let A : Mat F d := LinearMap.toMatrix' (Pᵀ.mulVecLin.comp (Y.comp q))
  have eq (u v) : dotProduct u (A *ᵥ v) = dotProduct (Y (q v)) (X (q u)) := by
    rw [show A *ᵥ v = Pᵀ *ᵥ Y (q v) from LinearMap.toMatrix'_mulVec _ _,
      dotProduct_transpose_mulVec,pq]
  have sym : A.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have h := (eq (Pi.single j 1) (Pi.single i 1)).trans
      ((hi _ _).trans (eq _ _).symm)
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using h
  refine ⟨P,A,f,sym,pinj,px,fun z y => ?_⟩
  have rel (a) : Pᵀ *ᵥ Y a = A *ᵥ (f a) := by
    apply test_eq
    intro u
    rw [dotProduct_transpose_mulVec,pq,eq,hi,← px a,pq (f a),hi (q u)]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    exact rel _
  intro h
  have orth (a) : dotProduct (y - Y (q z)) (X a) = 0 := by
    rw [← px a,← dotProduct_transpose_mulVec,mulVec_sub,h,rel,fq,sub_self,dotProduct_zero]
  obtain ⟨a,ha,hb⟩ := hv _ orth
  have hf : f a = 0 := pinj (by rw [px,ha,mulVec_zero])
  exact ⟨a + q z,by rw [map_add,hf,fq,zero_add],by rw [map_add,hb,sub_add_cancel]⟩

def solutions (D : Mat F m) := LinearMap.ker (Y - D.mulVecLin.comp X)

theorem passes (D : Mat F m) (a) :
    a ∈ solutions X Y D ↔ Y a = D *ᵥ X a := by simp [solutions,sub_eq_zero]

variable [FiniteDimensional F E] [CharP F 2] {ι : Type}

theorem compression (hi : isotropic X Y) (hv : vertical X Y) :
    let d := finrank F (LinearMap.range X)
    ∃ (P : Matrix (Fin m) (Fin d) F) (A : Mat F d),
      A.IsSymm ∧ Function.Injective P.mulVec ∧
      ∀ (D : ι → Mat F m) (I : Finset ι) (t : ι → F),
        finrank F (solutions X Y (∑ i ∈ I, t i • D i)) =
          excess (finrank F (ker X ⊓ ker Y : Submodule F E))
            (pencil A (fun i => cut P (D i)) I t) := by
  obtain ⟨P,A,f,sym,pinj,px,eq⟩ := normal X Y hi hv
  refine ⟨P,A,sym,pinj, fun D I t => ?_⟩
  let L := solutions X Y (∑ i ∈ I, t i • D i)
  let M := pencil A (fun i => cut P (D i)) I t
  let r := f.comp L.subtype
  have ran : LinearMap.range r = ker M.mulVecLin := by
    ext z
    rw [mem_ker,mulVecLin_apply, relates,← eq]
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨a.val,rfl,?_⟩
      change Y a.val = _ *ᵥ (P *ᵥ f a.val)
      rw [px]
      exact (passes X Y _ _).mp a.property
    rintro ⟨a,rfl,ha⟩
    rw [px] at ha
    exact ⟨⟨a,(passes X Y _ _).mpr ha⟩,rfl⟩
  have core : Submodule.map L.subtype (ker r) = ker X ⊓ ker Y := by
    ext a
    constructor
    · rintro ⟨u,hu,rfl⟩
      have h : f u.val = 0 := hu
      have xz : X u.val = 0 := by rw [← px,h,mulVec_zero]
      exact ⟨xz,LinearMap.mem_ker.mpr (by
        change Y u.val = 0
        rw [(passes X Y _ _).mp u.property,xz,mulVec_zero])⟩
    rintro ⟨hx,hy⟩
    change X a = 0 at hx
    change Y a = 0 at hy
    have ha : a ∈ L := (passes X Y _ _).mpr (by rw [hx,hy,mulVec_zero])
    refine ⟨⟨a,ha⟩,?_,rfl⟩
    change f a = 0
    exact pinj (by rw [px,hx,mulVec_zero])
  have h := r.finrank_range_add_finrank_ker
  rw [ran,← Submodule.finrank_map_subtype_eq L,core,add_comm] at h
  exact h.symm


theorem minimum {K : Type} [Field K] [CharP K 2]
    (hi : isotropic X Y) (hv : vertical X Y)
    (D : ι → Mat F m) (hd : ∀ i, block (D i)) (I : Finset ι)
    (g : MvPolynomial ι F →+* K) (inj : Function.Injective g) :
    let d := finrank F (LinearMap.range X)
    let h := finrank F (ker X ⊓ ker Y : Submodule F E)
    let f := g.comp (MvPolynomial.C : F →+* MvPolynomial ι F)
    ∃ (P : Matrix (Fin m) (Fin d) F) (A : Mat F d),
      A.IsSymm ∧ Function.Injective P.mulVec ∧
      (∀ t : ι → F, finrank F (solutions X Y (∑ i ∈ I, t i • D i)) =
        excess h (pencil A (fun i => cut P (D i)) I t)) ∧
      IsLeast {s | ∃ t : ι → F, (∀ i, t i = 0 ∨ t i = 1) ∧
        s = finrank F (solutions X Y (∑ i ∈ I, t i • D i))}
        (h + d - (pencil (f.mapMatrix A) (fun i => f.mapMatrix (cut P (D i)))
          I (fun i => g (MvPolynomial.X i))).rank) := by
  intro d h f
  obtain ⟨P,A,ha,hp,eq⟩ := compression (ι := ι) X Y hi hv
  refine ⟨P,A,ha,hp,eq D I,?_⟩
  simp_rw [eq]
  exact (least_nullity A _ I ha (fun i => cut_block P (hd i)) h g inj).1

end AllGenusPrimeTwist.Projection
