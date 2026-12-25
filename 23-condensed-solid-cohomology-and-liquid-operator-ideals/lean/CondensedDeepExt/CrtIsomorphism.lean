import CondensedDeepExt.CrtFinite

/-!
An explicit isomorphism of light condensed abelian groups from the
factorial completion to the categorical product of its prime completions.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt.Crt
local notation "Fr" => LiquidNullSequence.Free
variable {T U : LightProfinite.{0}}

def primeFamily (p : Nat.Primes) (f : Fr T ⟶ ProfiniteIntegers) : Family (primeBase p) T :=
  fun i => global f (place_pos (prime_lower p) i)

lemma prime_compatible (p : Nat.Primes) (f : Fr T ⟶ ProfiniteIntegers) :
    Compatible (primeFamily p f) :=
  fun i t => global_red f _ _ (place_chain (primeBase p) i) t

def component (p : Nat.Primes) (f : Fr T ⟶ ProfiniteIntegers) : Fr T ⟶ Adic p.val :=
  (residues_surjective (prime_lower p) (prime_compatible p f)).choose

lemma component_spec (p : Nat.Primes) (f : Fr T ⟶ ProfiniteIntegers) :
    residues (component p f) = primeFamily p f :=
  (residues_surjective (prime_lower p) (prime_compatible p f)).choose_spec

lemma component_local (p : Nat.Primes) (f : Fr T ⟶ ProfiniteIntegers) (i : ℕ) (t : T) :
    localDigit p (component p f) i t = global f (pow_pos p.2.pos i) t := by
  change red (power_at p i) (residues (component p f) i t) = _
  rw [component_spec]
  exact global_red f _ _ (power_at p i) t

def componentHom (p : Nat.Primes) (T : LightProfinite.{0}) :
    (Fr T ⟶ ProfiniteIntegers) →+ (Fr T ⟶ Adic p.val) :=
  AddMonoidHom.mk' (component p) (by
    intro f g
    apply section_ext (prime_lower p)
    intro i t
    rw [residues_add, component_spec, component_spec, component_spec]
    simp only [primeFamily, global, LocallyConstant.add_apply, LocallyConstant.map_apply,
      Function.comp_apply, residues_add, map_add])

lemma component_natural (p : Nat.Primes) (u : U ⟶ T) (f : Fr T ⟶ ProfiniteIntegers) :
    componentHom p U (freeProfinite.map u ≫ f) = freeProfinite.map u ≫ componentHom p T f := by
  change component p (freeProfinite.map u ≫ f) = freeProfinite.map u ≫ component p f
  apply section_ext (prime_lower p)
  intro i t
  rw [residues_natural, component_spec, component_spec]
  simp only [primeFamily, global, LocallyConstant.map_apply, Function.comp_apply, residues_natural]

def primeProjection (p : Nat.Primes) : ProfiniteIntegers ⟶ Adic p.val :=
  homOfFreeSections (componentHom p) (component_natural p)

lemma primeProjection_spec (p : Nat.Primes) (f : Fr T ⟶ ProfiniteIntegers) :
    f ≫ primeProjection p = component p f :=
  homOfFreeSections_spec (componentHom p) (component_natural p) T f

abbrev factors (p : Nat.Primes) := Adic p.val

def project : ProfiniteIntegers ⟶ ∏ᶜ factors :=
  Pi.lift primeProjection

lemma project_π (f : Fr T ⟶ ProfiniteIntegers) (p : Nat.Primes) :
    (f ≫ project) ≫ Pi.π factors p = component p f := by
  rw [Category.assoc, project, Pi.lift_comp_π, primeProjection_spec]

theorem project_bijective (T : LightProfinite.{0}) :
    Function.Bijective (fun f : Fr T ⟶ ProfiniteIntegers => f ≫ project) := by
  constructor
  · intro f g h
    apply global_injective
    intro p i t
    change f ≫ project = g ≫ project at h
    rw [← component_local, ← component_local, ← project_π, ← project_π, h]
  · intro v
    let f : Pieces T := fun p => v ≫ Pi.π factors p
    obtain ⟨g, hg⟩ := residues_surjective factorial_lower (glued_compatible f)
    refine ⟨g, Pi.hom_ext _ _ (fun p => ?_)⟩
    change (g ≫ project) ≫ Pi.π factors p = f p
    rw [project_π]
    apply local_ext p
    intro i t
    rw [component_local, glued_global f hg]

def projectSections (T : LightProfinite.{0}) :
    (Fr T ⟶ ProfiniteIntegers) ≃+ (Fr T ⟶ ∏ᶜ factors) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun f => f ≫ project)
    (by intro f g; rw [Preadditive.add_comp])) (project_bijective T)

def assembleSections (T : LightProfinite.{0}) :
    (Fr T ⟶ ∏ᶜ factors) →+ (Fr T ⟶ ProfiniteIntegers) :=
  (projectSections T).symm.toAddMonoidHom

lemma reassemble (v : Fr T ⟶ ∏ᶜ factors) : assembleSections T v ≫ project = v :=
  (projectSections T).apply_symm_apply v

lemma assemble_natural (u : U ⟶ T) (v : Fr T ⟶ ∏ᶜ factors) :
    assembleSections U (freeProfinite.map u ≫ v) = freeProfinite.map u ≫ assembleSections T v := by
  apply (project_bijective U).injective
  dsimp only
  rw [reassemble, Category.assoc, reassemble]

def assemble : (∏ᶜ factors) ⟶ ProfiniteIntegers :=
  homOfFreeSections assembleSections assemble_natural

lemma assemble_spec (v : Fr T ⟶ ∏ᶜ factors) :
    v ≫ assemble = assembleSections T v :=
  homOfFreeSections_spec assembleSections assemble_natural T v

def profiniteIso : ProfiniteIntegers ≅ ∏ᶜ (fun p : Nat.Primes => Adic p.val) where
  hom := project
  inv := assemble
  hom_inv_id := by
    apply hom_ext_freeSections
    intro T f
    rw [← Category.assoc, assemble_spec, Category.comp_id]
    exact (projectSections T).symm_apply_apply f
  inv_hom_id := by
    apply hom_ext_freeSections
    intro T v
    rw [← Category.assoc, assemble_spec, reassemble, Category.comp_id]

theorem profiniteIso_local (f : Fr T ⟶ ProfiniteIntegers) (p : Nat.Primes) (i : ℕ) (t : T) :
    localDigit p ((f ≫ profiniteIso.hom) ≫ Pi.π factors p) i t =
      global f (pow_pos p.2.pos i) t := by
  change localDigit p ((f ≫ project) ≫ Pi.π factors p) i t = _
  rw [project_π, component_local]

theorem profiniteIso_glue (v : Fr T ⟶ ∏ᶜ factors) (i : ℕ) :
    residues (v ≫ profiniteIso.inv) i = gluedFamily (fun p => v ≫ Pi.π factors p) i := by
  let f : Pieces T := fun p => v ≫ Pi.π factors p
  obtain ⟨g, hg⟩ := residues_surjective factorial_lower (glued_compatible f)
  have e : v ≫ profiniteIso.inv = g := by
    apply (project_bijective T).injective
    change (v ≫ assemble) ≫ project = g ≫ project
    rw [assemble_spec, reassemble]
    apply Pi.hom_ext
    intro p
    rw [project_π]
    apply local_ext p
    intro k t
    rw [component_local, glued_global f hg]
  rw [e, hg]

end CondensedDeepExt.Crt
