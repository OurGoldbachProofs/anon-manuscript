import CondensedZenith.KoszulPower
import CondensedApex.DivisionDual

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard
variable {p d e : ℕ}

abbrev poly (p d : ℕ) := Fin d → (Adic p ⟶ Adic p)

def alongX (g : poly p d) : plane p ⟶ plane p :=
  outer (fun i => powerFunctor.map (g i))

def alongY (h : poly p e) : plane p ⟶ plane p :=
  powerFunctor.map (distinguished h)

def reduceY (hp : 2 ≤ p) (h : poly p e) : series p ⟶ block (Adic p) e :=
  cokernel.π _ ≫ (division hp h).hom

def reduceBoth (hp : 2 ≤ p) (a : Fin d → (series p ⟶ series p)) (h : poly p e) :
    plane p ⟶ block (block (Adic p) e) d :=
  remainder hp a ≫ diagonalMap d (reduceY hp h)

/-- The first polynomial may have operator coefficients involving the second variable. -/
theorem triangular (hp : 2 ≤ p) (a : Fin d → (series p ⟶ series p)) (h : poly p e)
    (hc : ∀ i, a i ≫ distinguished h = distinguished h ≫ a i) :
    Resolution (outer a) (alongY h) (reduceBoth hp a h) :=
  of_regular (outer_exact hp a) (diagonal_exact d (exact_division hp h))
    (outer_commutes hc) (remainder_natural hp hc)

def normalForm (hp : 2 ≤ p) (g : poly p d) (h : poly p e) :
    plane p ⟶ block (block (Adic p) e) d :=
  reduceBoth hp (fun i => powerFunctor.map (g i)) h

theorem resolution (hp : 2 ≤ p) (g : poly p d) (h : poly p e) :
    Resolution (alongX g) (alongY h) (normalForm hp g h) :=
  triangular hp _ _ (fun i => distinguished_natural hp h (g i))

abbrev quotient (g : poly p d) (h : poly p e) :=
  cokernel (first (alongX g) (alongY h))

def quotient_rectangle (hp : 2 ≤ p) (g : poly p d) (h : poly p e) :
    quotient g h ≅ block (Adic p) (d*e) :=
  let s := resolution hp g h
  quotientIso s.exactAtBase s.epi ≪≫ rectangle _ _ _

def internal_rectangle (hp : 2 ≤ p) (g : poly p d) (h : poly p e) :
    (ihom (D₀ (quotient g h))).obj (target hp) ≅ D₀ (block (Adic p) (d*e)) :=
  changeInput (fromHeart.mapIso (quotient_rectangle hp g h)) _ ≪≫ selfDual hp _

theorem external_rectangle (hp : 2 ≤ p) (g : poly p d) (h : poly p e) :
    SingleHom (quotient g h) (Adic p) 0 (Fin (d*e) → Points (Adic p)) := by
  apply PureExt.single
  apply pure_move (extSourceIso (Adic p) (quotient_rectangle hp g h))
  constructor
  · exact ⟨(extBlock p (d*e) 0).trans
      (AddEquiv.piCongrRight fun _ => Abelian.Ext.addEquiv₀.trans (adic_end hp))⟩
  rintro (_ | n) hn
  · exact False.elim (hn rfl)
  have := adic_self_ext hp n
  exact (extBlock p (d*e) (n+1)).toEquiv.subsingleton

end CondensedZenith.Koszul
