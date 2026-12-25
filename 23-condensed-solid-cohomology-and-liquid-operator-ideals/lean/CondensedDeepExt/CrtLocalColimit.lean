import CondensedDeepExt.CrtPrime
import CondensedDeepExt.CrtTowers

noncomputable section
open CategoryTheory CategoryTheory.Limits
open LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt.Crt
local notation "Fr" => LiquidNullSequence.Free

section Coverage

variable {D : ℕ ⥤ LightCondAb} {s : Cocone D}

/-- A cocone whose legs are monic and cover sections over every light profinite. -/
structure Covers (s : Cocone D) : Prop where
  mono : ∀ n, Mono (s.ι.app n)
  factors : ∀ (T : LightProfinite.{0}) (x : Fr T ⟶ s.pt),
    ∃ (n : ℕ) (a : Fr T ⟶ D.obj n), a ≫ s.ι.app n = x

variable (h : Covers s) (t : Cocone D) {T U : LightProfinite.{0}}

def descend (x : Fr T ⟶ s.pt) (hs : Covers s) : Fr T ⟶ t.pt :=
  (hs.factors T x).choose_spec.choose ≫ t.ι.app (hs.factors T x).choose

lemma descend_at (n : ℕ) (a : Fr T ⟶ D.obj n) :
    descend t (a ≫ s.ι.app n) h = a ≫ t.ι.app n := by
  let v := h.factors T (a ≫ s.ι.app n)
  let m := v.choose
  let b := v.choose_spec.choose
  let j := homOfLE (le_max_left m n)
  let i := homOfLE (le_max_right m n)
  have hm := h.mono (max m n)
  have he : b ≫ D.map j = a ≫ D.map i := by
    apply (cancel_mono (s.ι.app (max m n))).mp
    rw [Category.assoc,Category.assoc,s.w,s.w]
    exact v.choose_spec.choose_spec
  change b ≫ t.ι.app m = _
  rw [← t.w j, ← Category.assoc, he, Category.assoc, t.w]

def descendHom (T : LightProfinite.{0}) : (Fr T ⟶ s.pt) →+ (Fr T ⟶ t.pt) :=
  AddMonoidHom.mk' (fun x => descend t x h) (by
    intro x y
    obtain ⟨n,a,rfl⟩ := h.factors T x
    obtain ⟨m,b,rfl⟩ := h.factors T y
    let i := homOfLE (le_max_left n m)
    let j := homOfLE (le_max_right n m)
    rw [← s.w i, ← s.w j, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
      descend_at, descend_at, descend_at, Preadditive.add_comp])

lemma descend_natural (u : U ⟶ T) (x : Fr T ⟶ s.pt) :
    descendHom h t U (freeProfinite.map u ≫ x) =
      freeProfinite.map u ≫ descendHom h t T x := by
  change descend t _ h = _ ≫ descend t _ h
  obtain ⟨n,a,rfl⟩ := h.factors T x
  rw [← Category.assoc, descend_at, descend_at, Category.assoc]

def coveredColimit (h : Covers s) : IsColimit s := by
  let f := fun t : Cocone D => homOfFreeSections (descendHom h t) (descend_natural h t)
  have hf (t : Cocone D) (n : ℕ) : s.ι.app n ≫ f t = t.ι.app n := by
    apply hom_ext_freeSections
    intro T a
    rw [← Category.assoc]
    exact (homOfFreeSections_spec (descendHom h t) (descend_natural h t) _ _).trans
      (descend_at h t _ _)
  refine IsColimit.mk f hf ?_
  intro t g hg
  apply hom_ext_freeSections
  intro T x
  obtain ⟨n,a,rfl⟩ := h.factors T x
  rw [Category.assoc, Category.assoc, hg, hf]

end Coverage

variable {p : ℕ} {w : ℕ → ℕ}

lemma kill_section {T : LightProfinite.{0}} (x : Fr T ⟶ disc (Primary p)) :
    ∃ n : ℕ, p ^ n • x = 0 := by
  classical
  let a := readLC T x
  choose k hk using (fun z : Primary p => primary_power z)
  let n := a.range_finite.toFinset.sup k
  refine ⟨n, (readLC T).injective ?_⟩
  rw [map_nsmul,map_zero]
  apply LocallyConstant.ext
  intro t
  have h : k (a t) ≤ n :=
    Finset.le_sup (a.range_finite.mem_toFinset.mpr (Set.mem_range_self t))
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le h
  change (p ^ n • a) t = (0 : Primary p)
  rw [LocallyConstant.smul_apply,e,pow_add,mul_comm,mul_smul,hk,smul_zero]

lemma local_bounded {T : LightProfinite.{0}} (x : Fr T ⟶ LocalField p) :
    ∃ (n : ℕ) (a : Fr T ⟶ Adic p), a ≫ localFromH p = p ^ n • x := by
  have := (local_exact_h p).mono_f
  obtain ⟨n,hn⟩ := kill_section (x ≫ localToD p)
  refine ⟨n, (local_exact_h p).exact.lift' _ ?_⟩
  rw [Preadditive.nsmul_comp]
  exact hn

abbrev localDiagram (p : ℕ) (w : ℕ → ℕ) : ℕ ⥤ LightCondAb :=
  Functor.ofSequence (X := fun _ => Adic p) (fun i => w i • 𝟙 (Adic p))

def localLeg (hi : ∀ i, IsIso (place w i • 𝟙 (LocalField p))) (i : ℕ) :
    Adic p ⟶ LocalField p :=
  localFromH p ≫ @CategoryTheory.inv _ _ _ _ (place w i • 𝟙 (LocalField p)) (hi i)

lemma localLeg_spec (hi : ∀ i, IsIso (place w i • 𝟙 (LocalField p))) (i : ℕ) :
    place w i • localLeg hi i = localFromH p := by
  have := hi i
  have e : localLeg hi i ≫ (place w i • 𝟙 (LocalField p)) = localFromH p := by
    unfold localLeg
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rwa [Preadditive.comp_nsmul, Category.comp_id] at e

lemma localLeg_step (hi : ∀ i, IsIso (place w i • 𝟙 (LocalField p))) (i : ℕ) :
    w i • localLeg hi (i+1) = localLeg hi i := by
  have := hi i
  apply (cancel_mono (place w i • 𝟙 (LocalField p))).mp
  rw [Preadditive.comp_nsmul, Preadditive.comp_nsmul, Category.comp_id, Category.comp_id,
    ← mul_smul, mul_comm, ← show place w (i+1) = w i * place w i from rfl,
    localLeg_spec, localLeg_spec]

abbrev localCocone (hi : ∀ i, IsIso (place w i • 𝟙 (LocalField p))) :
    Cocone (localDiagram p w) where
  pt := LocalField p
  ι := NatTrans.ofSequence (localLeg hi) (by
    intro i
    erw [show (localDiagram p w).map (homOfLE (i.le_add_right 1)) = w i • 𝟙 (Adic p) from
      Functor.ofSequence_map_homOfLE_succ _ _, Preadditive.nsmul_comp, Category.id_comp,
      Functor.const_obj_map, Category.comp_id, localLeg_step])

lemma localCovers (hi : ∀ i, IsIso (place w i • 𝟙 (LocalField p)))
    (hd : ∀ n, ∃ i, p^n ∣ place w i) : Covers (localCocone hi) where
  mono i := by
    have := hi i
    have hm : Mono (localFromH p) := (local_exact_h p).mono_f
    change Mono (localLeg hi i)
    unfold localLeg
    infer_instance
  factors T x := by
    obtain ⟨n,a,ha⟩ := local_bounded (p := p) x
    obtain ⟨i,b,hb⟩ := hd n
    have := hi i
    refine ⟨i,b • a,?_⟩
    change (b • a) ≫ localLeg hi i = _
    apply (cancel_mono (place w i • 𝟙 (LocalField p))).mp
    rw [Category.assoc, Preadditive.comp_nsmul, Category.comp_id, localLeg_spec,
      Preadditive.nsmul_comp, ha, Preadditive.comp_nsmul, Category.comp_id, hb,
      ← mul_smul, mul_comm]

lemma prime_leg_iso (hp : 2 ≤ p) (i : ℕ) :
    IsIso (place (fixedBase p) i • 𝟙 (LocalField p)) := by
  induction i with
  | zero =>
    rw [place, one_smul]
    infer_instance
  | succ i ih =>
    have := local_mul_iso hp
    rw [place, show fixedBase p i = p from rfl,
      show (p * place (fixedBase p) i) • 𝟙 (LocalField p) =
        (p • 𝟙 _) ≫ (place (fixedBase p) i • 𝟙 _) by
          rw [Preadditive.nsmul_comp, Category.id_comp, mul_smul]]
    infer_instance

def localIsColimit (hp : 2 ≤ p) : IsColimit (localCocone (prime_leg_iso hp)) :=
  coveredColimit (localCovers _ (fun n => ⟨n,dvd_of_eq (place_power p n).symm⟩))

/-- The local pushout identifies with the colimit under repeated multiplication by p. -/
def localColimitIso (hp : 2 ≤ p) :
    colimit (localDiagram p (fixedBase p)) ≅ LocalField p :=
  colimit.isoColimitCocone ⟨_, localIsColimit hp⟩

theorem localColimitIso_stage (hp : 2 ≤ p) (i : ℕ) :
    p ^ i • (colimit.ι (localDiagram p (fixedBase p)) i ≫ (localColimitIso hp).hom) =
      localFromH p := by
  have e : colimit.ι (localDiagram p (fixedBase p)) i ≫ (localColimitIso hp).hom =
      localLeg (prime_leg_iso hp) i :=
    colimit.isoColimitCocone_ι_hom ⟨_, localIsColimit hp⟩ i
  rw [e, ← place_power]
  exact localLeg_spec _ _

lemma factorial_leg_iso (hp : Nat.Prime p) (i : ℕ) :
    IsIso (place factorialBase i • 𝟙 (LocalField p)) :=
  local_scalar_iso hp (place_pos factorial_lower i).ne'

def localFactorialIsColimit (hp : Nat.Prime p) :
    IsColimit (localCocone (factorial_leg_iso hp)) :=
  coveredColimit (localCovers _ (fun n =>
    ⟨p ^ n, by rw [place_factorial]; exact Nat.dvd_factorial (pow_pos hp.pos n) (Nat.le_succ _)⟩))

/-- For a prime the factorial localization gives the same local field. -/
def localFactorialIso (hp : Nat.Prime p) :
    colimit (factorialDiagram (Adic p)) ≅ LocalField p :=
  colimit.isoColimitCocone ⟨_, localFactorialIsColimit hp⟩

theorem localFactorialIso_stage (hp : Nat.Prime p) (i : ℕ) :
    (i+1).factorial • (colimit.ι (factorialDiagram (Adic p)) i ≫ (localFactorialIso hp).hom) =
      localFromH p := by
  have e : colimit.ι (factorialDiagram (Adic p)) i ≫ (localFactorialIso hp).hom =
      localLeg (factorial_leg_iso hp) i :=
    colimit.isoColimitCocone_ι_hom ⟨_, localFactorialIsColimit hp⟩ i
  rw [e, ← place_factorial]
  exact localLeg_spec _ _

end CondensedDeepExt.Crt
