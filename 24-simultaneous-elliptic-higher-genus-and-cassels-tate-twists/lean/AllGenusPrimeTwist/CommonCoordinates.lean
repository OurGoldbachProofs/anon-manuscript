import AllGenusPrimeTwist.Projection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Keep the fixed coordinates horizontal while reducing to the active ones.
No transversality of the projection is needed. -/
namespace AllGenusPrimeTwist.Projection
open LinearMap Matrix Module Thin
variable {F E V : Type} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup V] [Module F V]
variable {m k : ℕ}

theorem extend (R : E →ₗ[F] V) (u : E →ₗ[F] F)
    (h : ∀ a, R a = 0 → u a = 0) :
    ∃ t : V →ₗ[F] F, ∀ a, t (R a) = u a := by
  obtain ⟨q,hq⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  obtain ⟨t,ht⟩ := (u.comp q).exists_extend
  refine ⟨t,fun a => ?_⟩
  have z : R (q (R.rangeRestrict a)) = R a := congrArg Subtype.val
    (DFunLike.congr_fun hq (R.rangeRestrict a))
  have e := h (q (R.rangeRestrict a) - a) (by rw [map_sub,z,sub_self])
  rw [map_sub,sub_eq_zero] at e
  exact (DFunLike.congr_fun ht (R.rangeRestrict a)).trans e

variable (X Y : E →ₗ[F] Col F m) (R U : E →ₗ[F] Col F k)

def orthogonal : Prop :=
  ∀ a b, dotProduct (Y a) (X b) + dotProduct (U a) (R b) =
    dotProduct (Y b) (X a) + dotProduct (U b) (R a)

def faithful : Prop :=
  ∀ a, X a = 0 → R a = 0 → Y a = 0 → U a = 0 → a = 0

def functional : E →ₗ[F] Dual F (Col F m × Col F k) where
  toFun a := ((dotProductBilin F F (Y a)).comp (LinearMap.fst ..)) +
    ((dotProductBilin F F (U a)).comp (LinearMap.snd ..))
  map_add' a b := by apply LinearMap.ext; intro x; simp; abel
  map_smul' c a := by apply LinearMap.ext; intro x; simp

theorem evaluate (a : E) (v : Col F m × Col F k) :
    functional Y U a v = dotProduct (Y a) v.1 + dotProduct (U a) v.2 := rfl

theorem fixed_isotropic (hi : orthogonal X Y R U) :
    isotropic (X.domRestrict (ker R)) (Y.domRestrict (ker R)) := by
  intro a b
  have ha : R a.val = 0 := a.property
  have hb : R b.val = 0 := b.property
  change dotProduct (Y a.val) (X b.val) = dotProduct (Y b.val) (X a.val)
  simpa only [ha,hb,dotProduct_zero,add_zero] using hi a.val b.val

variable [FiniteDimensional F E]

theorem dual_range (hi : orthogonal X Y R U) (hf : faithful X Y R U)
    (hd : finrank F E = m + k) :
    LinearMap.range ((functional Y U).domRestrict (ker (X.prod R))) =
      (LinearMap.range (X.prod R)).dualAnnihilator := by
  let B := X.prod R
  let f := (functional Y U).domRestrict (ker B)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro a h
    have zh : (X a.val,R a.val) = (0,0) := a.property
    have hz (v : Col F m × Col F k) : dotProduct (Y a.val) v.1 + dotProduct (U a.val) v.2 = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp h) v
    apply Subtype.ext
    apply hf _ (congrArg Prod.fst zh) (congrArg Prod.snd zh)
    · ext i
      simpa using hz (Pi.single i 1,0)
    ext i
    simpa using hz (0,Pi.single i 1)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨a,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨b,rfl⟩
    have zh : (X a.val,R a.val) = (0,0) := a.property
    have hx : X a.val = 0 := congrArg Prod.fst zh
    have hr : R a.val = 0 := congrArg Prod.snd zh
    change dotProduct (Y a.val) (X b) + dotProduct (U a.val) (R b) = 0
    rw [hi,hx,hr,dotProduct_zero,dotProduct_zero,add_zero]
  change finrank F (LinearMap.range B).dualAnnihilator ≤ finrank F (LinearMap.range f)
  rw [LinearMap.finrank_range_of_inj inj]
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range B)
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at eq
  have := B.finrank_range_add_finrank_ker
  omega

theorem fixed_vertical (hi : orthogonal X Y R U) (hf : faithful X Y R U)
    (hd : finrank F E = m + k) :
    vertical (X.domRestrict (ker R)) (Y.domRestrict (ker R)) := by
  intro y hy
  let u := (dotProductBilin F F y).comp X
  obtain ⟨t,ht⟩ := extend R u (fun a ha => hy ⟨a,ha⟩)
  let s : Dual F (Col F m × Col F k) :=
    (dotProductBilin F F y).comp (LinearMap.fst ..) - t.comp (LinearMap.snd ..)
  have mem : s ∈ (LinearMap.range (X.prod R)).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨a,rfl⟩
    change u a - t (R a) = 0
    rw [ht,sub_self]
  rw [← dual_range X Y R U hi hf hd] at mem
  obtain ⟨a,ha⟩ := mem
  have zh : (X a.val,R a.val) = (0,0) := a.property
  refine ⟨⟨a.val,congrArg Prod.snd zh⟩,congrArg Prod.fst zh,?_⟩
  change Y a.val = y
  ext i
  have e := DFunLike.congr_fun ha (Pi.single i 1,0)
  change dotProduct (Y a.val) (Pi.single i 1) + dotProduct (U a.val) 0 =
    dotProduct y (Pi.single i 1) - t 0 at e
  simpa using e


omit [FiniteDimensional F E] in
theorem lift_finrank (R : E →ₗ[F] Col F k) (D : Mat F m) :
    finrank F (ker R ⊓ solutions X Y D : Submodule F E) =
      finrank F (solutions (X.domRestrict (ker R)) (Y.domRestrict (ker R)) D) := by
  rw [← Submodule.finrank_map_subtype_eq (ker R)]
  suffices ker R ⊓ solutions X Y D = Submodule.map (ker R).subtype
      (solutions (X.domRestrict (ker R)) (Y.domRestrict (ker R)) D) by rw [this]
  ext a
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨⟨a,ha⟩,(passes _ _ _ _).mpr ((passes X Y D _).mp h),rfl⟩
  rintro ⟨b,hb,rfl⟩
  exact ⟨b.property,(passes X Y D _).mpr ((passes _ _ _ _).mp hb)⟩

omit [FiniteDimensional F E] in
theorem lift_core (R : E →ₗ[F] Col F k) :
    finrank F (ker R ⊓ (ker X ⊓ ker Y) : Submodule F E) =
      finrank F (ker (X.domRestrict (ker R)) ⊓ ker (Y.domRestrict (ker R)) :
        Submodule F (ker R)) := by
  rw [← Submodule.finrank_map_subtype_eq (ker R)]
  suffices ker R ⊓ (ker X ⊓ ker Y) = Submodule.map (ker R).subtype
      (ker (X.domRestrict (ker R)) ⊓ ker (Y.domRestrict (ker R))) by rw [this]
  ext a
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨⟨a,ha⟩,⟨h.1,h.2⟩,rfl⟩
  rintro ⟨b,hb,rfl⟩
  exact ⟨b.property,hb.1,hb.2⟩

/-- The sharp minimum for a system in adapted local coordinates.
R records the equations common to all choices. The hypotheses only concern
the old diagonal space, the supports of the switches, and the scalar field. -/
theorem fixed_minimum {K ι : Type} [CharP F 2] [Field K] [CharP K 2]
    (hi : orthogonal X Y R U) (hf : faithful X Y R U) (hd : finrank F E = m+k)
    (D : ι → Mat F m) (hb : ∀ i, block (D i)) (I : Finset ι)
    (g : MvPolynomial ι F →+* K) (inj : Function.Injective g) :
    let d := finrank F (LinearMap.range (X.domRestrict (ker R)))
    let h := finrank F (ker R ⊓ (ker X ⊓ ker Y) : Submodule F E)
    let f := g.comp (MvPolynomial.C : F →+* MvPolynomial ι F)
    ∃ (P : Matrix (Fin m) (Fin d) F) (A : Mat F d),
      A.IsSymm ∧ Function.Injective P.mulVec ∧
      (∀ t : ι → F, finrank F (ker R ⊓ solutions X Y (∑ i ∈ I, t i • D i) : Submodule F E) =
        excess h (pencil A (fun i => cut P (D i)) I t)) ∧
      IsLeast {s | ∃ t : ι → F, (∀ i, t i = 0 ∨ t i = 1) ∧
        s = finrank F (ker R ⊓ solutions X Y (∑ i ∈ I, t i • D i) : Submodule F E)}
        (h + d - (pencil (f.mapMatrix A) (fun i => f.mapMatrix (cut P (D i)))
          I (fun i => g (MvPolynomial.X i))).rank) := by
  simp_rw [lift_finrank,lift_core]
  exact minimum _ _ (fixed_isotropic X Y R U hi) (fixed_vertical X Y R U hi hf hd) D hb I g inj

end AllGenusPrimeTwist.Projection
