import CondensedFrontier.Growth
import CondensedFrontier.Divisibility
import CondensedFrontier.Residue

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier.Scale
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ} {T : LightProfinite.{0}}
variable {a b c : Weight}

def dilate (p : ℕ) (f : ℕ → ℕ) : series p ⟶ series p :=
  assemble fun i => p ^ (f i) • coord (Adic p) i

lemma dilate_coord (p : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    dilate p f ≫ coord (Adic p) i = p ^ (f i) • coord (Adic p) i :=
  assemble_coord _ _

lemma regular (hp : 2 ≤ p) (X : A) (k : ℕ) :
    Function.Injective (fun u : X ⟶ Adic p => p^k • u) := by
  induction k with
  | zero => intro u v h; simpa using h
  | succ k ih =>
    have := adic_mono hp
    intro u v e
    apply ih
    apply (cancel_mono (mulAdic p)).mp
    rw [mulAdic,Preadditive.comp_nsmul,Category.comp_id,Preadditive.comp_nsmul,Category.comp_id]
    simpa only [pow_succ',mul_smul] using e

lemma dilate_mono (hp : 2 ≤ p) (f : ℕ → ℕ) : Mono (dilate p f) := by
  constructor
  intro X u v h
  apply Pi.hom_ext
  intro i
  apply regular hp X (f i)
  have e := congrArg (· ≫ coord (Adic p) i) h
  rw [Category.assoc,Category.assoc,dilate_coord,Preadditive.comp_nsmul,
    Preadditive.comp_nsmul] at e
  exact e

def step (p : ℕ) (a b : Weight) := dilate p fun i => a.val i - b.val i

lemma step_spec (p : ℕ) (h : a ≤ b) :
    step p a b ≫ dilate p b.val = dilate p a.val := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord _ i = _ ≫ coord _ i
  rw [Category.assoc,dilate_coord,Preadditive.comp_nsmul,step,dilate_coord,
    dilate_coord,← mul_smul,← pow_add,Nat.add_sub_of_le (h i)]
def stages (hp : 2 ≤ p) : Weight ⥤ A where
  obj _ := series p
  map {a b} _ := step p a b
  map_id a := by
    have := dilate_mono hp a.val
    apply (cancel_mono (dilate p a.val)).mp
    rw [step_spec _ le_rfl,Category.id_comp]
  map_comp {a b c} f g := by
    have := dilate_mono hp c.val
    apply (cancel_mono (dilate p c.val)).mp
    rw [Category.assoc,step_spec _ (leOfHom g),step_spec _ (leOfHom f),
      step_spec _ (leOfHom (f ≫ g))]

lemma weighted_range (hp : 2 ≤ p) (a : Weight) :
    dilate p a.val ≫ cokernel.π (includeSeq (Adic p)) = 0 := by
  apply hom_ext_freeSections
  intro T u
  have h : uniformNull (fun i => p^(a.val i) • (u ≫ coord (Adic p) i)) := by
    intro n
    obtain ⟨N,hN⟩ := a.tail n
    exact ⟨N,fun i hi => multiple_tail _ (hN i hi)⟩
  obtain ⟨v,hv,_⟩ := (uniform_iff hp _).mp h
  have e : u ≫ dilate p a.val = v ≫ includeSeq (Adic p) := by
    apply Pi.hom_ext
    intro i
    change _ ≫ coord _ i = _ ≫ coord _ i
    rw [Category.assoc,dilate_coord,Preadditive.comp_nsmul,Category.assoc,
      includeSeq,assemble_coord,hv]
  rw [← Category.assoc,e,Category.assoc,cokernel.condition,comp_zero,comp_zero]

def leg (hp : 2 ≤ p) (a : Weight) : series p ⟶ integral p :=
  have := integral_mono hp
  show series p ⟶ nullObject (Adic p) from
    Abelian.monoLift (includeSeq (Adic p)) (dilate p a.val) (weighted_range hp a)

def embed (p : ℕ) : integral p ⟶ series p := includeSeq (Adic p)

lemma leg_spec (hp : 2 ≤ p) (a : Weight) : leg hp a ≫ embed p = dilate p a.val :=
  have := integral_mono hp
  Abelian.monoLift_comp _ _ (weighted_range hp a)

lemma leg_mono (hp : 2 ≤ p) (a : Weight) : Mono (leg hp a) :=
  have := dilate_mono hp a.val
  mono_of_mono_fac (leg_spec hp a)

def cone (hp : 2 ≤ p) : Cocone (stages hp) where
  pt := integral p
  ι :=
    { app := fun i => leg hp i
      naturality := by
        intro i j f
        have : Mono (embed p) := integral_mono hp
        apply (cancel_mono (embed p)).mp
        change (step p i j ≫ leg hp j) ≫ _ = (leg hp i ≫ 𝟙 _) ≫ _
        rw [Category.comp_id,Category.assoc,leg_spec,leg_spec,step_spec p (leOfHom f)] }

end CondensedFrontier.Scale
