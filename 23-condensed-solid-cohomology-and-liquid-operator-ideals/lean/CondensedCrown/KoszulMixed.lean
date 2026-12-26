import CondensedCrown.KoszulMixedExt

/-! Height two with a scalar and a horizontal distinguished series. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
open CondensedApex.Corona
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

attribute [local instance] copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

lemma shift_base_change (f : X ⟶ Y) (d : ℕ) :
    shiftIter X d ≫ powerFunctor.map f = powerFunctor.map f ≫ shiftIter Y d := by
  have e : shiftRight X ≫ powerFunctor.map f = powerFunctor.map f ≫ shiftRight Y := by
    apply Pi.hom_ext
    rintro (_ | i)
    · change _ ≫ coord Y 0 = _ ≫ coord Y 0
      rw [Category.assoc,power_coord,← Category.assoc,shift_zero,zero_comp,Category.assoc,
        shift_zero,comp_zero]
    change _ ≫ coord Y (i+1) = _ ≫ coord Y (i+1)
    rw [Category.assoc,power_coord,← Category.assoc,shift_succ,Category.assoc,shift_succ,power_coord]
  induction d with
  | zero => erw [shiftIter,shiftIter,Category.id_comp]
  | succ d ih =>
    rw [shiftIter,Category.assoc,e,← Category.assoc,ih,Category.assoc,shiftIter]

abbrev reducePlane (p : ℕ) := powerFunctor.map (powerFunctor.map (cokernel.π (mulAdic p)))

lemma reduce_exact (hp : 2 ≤ p) :
    (ShortComplex.mk (p • 𝟙 (plane p)) (reducePlane p)
      (scaled (powerFunctor ⋙ powerFunctor) p).zero).ShortExact :=
  scaled_exact hp (powerFunctor ⋙ powerFunctor)

theorem mixed_pair (hp : 2 ≤ p) (d : ℕ) (a : plane p ⟶ plane p) :
    Resolution (p • 𝟙 (plane p)) (xShift p d + p • a)
      (reducePlane p ≫ prefixMap (specialLine p) d) := by
  refine of_regular (reduce_exact hp) (exact_prefix _ _) ?_ ?_
  · rw [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  have hz : (p • 𝟙 (plane p)) ≫ reducePlane p = 0 := (scaled (powerFunctor ⋙ powerFunctor) p).zero
  rw [Preadditive.nsmul_comp,Category.id_comp] at hz
  rw [Preadditive.add_comp,Preadditive.nsmul_comp,← Preadditive.comp_nsmul,hz,comp_zero,add_zero]
  exact shift_base_change _ _

/-- Interleaving countably many terms requires positive width. -/
def interleave (X : A) (d : ℕ) [NeZero d] : block (productSpace X) d ≅ productSpace X := by
  let j := Nat.divModEquiv d
  let read (i : ℕ × Fin d) := biproduct.π (windows (productSpace X) d) i.2 ≫ coord X i.1
  let u := assemble fun n => read (j n)
  let v := biproduct.lift (f := windows (productSpace X) d)
    fun i => assemble fun n => coord X (j.symm (n,i))
  have hu (n : ℕ) : u ≫ coord X n = read (j n) := assemble_coord _ _
  have hv (i : ℕ × Fin d) : v ≫ read i = coord X (j.symm i) := by
    unfold v read
    rw [← Category.assoc,biproduct.lift_π,assemble_coord]
  refine ⟨u,v,?_,?_⟩
  · apply biproduct.hom_ext
    intro i
    apply Pi.hom_ext
    intro n
    rw [Category.assoc,Category.assoc,Category.id_comp]
    change u ≫ v ≫ read (n,i) = read (n,i)
    rw [hv,hu,j.apply_symm_apply]
  apply Pi.hom_ext
  intro n
  change (v ≫ u) ≫ coord X n = 𝟙 _ ≫ coord X n
  rw [Category.assoc,hu,hv,j.symm_apply_apply,Category.id_comp]

abbrev mixed (d : ℕ) (a : Series p) := cokernel (first (p • 𝟙 (plane p)) (horizontal d a))

def mixed_line (hp : 2 ≤ p) (d : ℕ) [NeZero d] (a : Series p) : mixed d a ≅ specialLine p :=
  let h := mixed_pair hp d (action a)
  quotientIso h.exactAtBase h.epi ≪≫ interleave _ _

def mixed_quotient (hp : 2 ≤ p) (d : ℕ) (a : Series p) :
    mixed d a ≅ block (productSpace (disc (ZMod p))) d :=
  let h := mixed_pair hp d (action a)
  quotientIso h.exactAtBase h.epi ≪≫
    biproduct.mapIso (f := windows (specialLine p) d) (g := windows _ d)
      (fun _ => powerFunctor.mapIso (residueIso hp))

def mixed_internal (hp : 2 ≤ p) (d : ℕ) [NeZero d] (a : Series p) :
    (ihom (D₀ (mixed d a))).obj (target hp) ≅
      (D₀ (disc (Terms (ZMod p))))⟦(-1:ℤ)⟧ :=
  changeInput (fromHeart.mapIso (mixed_line hp d a)) _ ≪≫ line_internal hp

theorem mixed_external (hp : 2 ≤ p) (d : ℕ) [NeZero d] (a : Series p) :
    SingleHom (mixed d a) (Adic p) 1 (ULift.{1} (Terms (ZMod p))) :=
  (pure_move (extSourceIso _ (mixed_line hp d a)) (line_pure hp)).small

end CondensedCrown.Weierstrass
