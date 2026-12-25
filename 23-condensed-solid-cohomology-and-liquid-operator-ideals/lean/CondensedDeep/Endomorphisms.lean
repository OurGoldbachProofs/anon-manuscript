import CondensedDeep.AdicTarget

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {p : ℕ}
abbrev fixedBase (p : ℕ) := fun _ : ℕ => p

def testOne (p : ℕ) : (Adic p ⟶ Adic p) →+ (Fr Point ⟶ Adic p) :=
  AddMonoidHom.mk' (fun f => dirac 0 ≫ cokernel.π (radix (fixedBase p)) ≫ f)
    (by intro f g; rw [Preadditive.comp_add, Preadditive.comp_add])

lemma testOne_eval (f : Adic p ⟶ Adic p) (i : ℕ) (u : Point) :
    residues (testOne p f) i u = initial p _ (f ≫ reduction (fixedBase p) i) := by
  change readLC Point ((dirac 0 ≫ cokernel.π _ ≫ f) ≫ _) _ =
    coeff _ (cokernel.π _ ≫ f ≫ _) 0
  rw [Category.assoc, Category.assoc, coeff_dirac]

lemma testOne_inj (hp : 2 ≤ p) : Function.Injective (testOne p) := by
  intro f g he
  apply reduction_ext (w := fixedBase p) (fun _ => hp)
  intro i
  apply initial_injective (p := p)
  rw [← testOne_eval f i PUnit.unit, ← testOne_eval g i PUnit.unit, he]

lemma geometric_terms (p : ℕ) (v : Fr Point ⟶ Adic p) (i : ℕ) :
    ∃ x : Terms (Level (fixedBase p) i), ∀ j, x j = p^j • residues v i PUnit.unit := by
  let a := residues v i PUnit.unit
  have h := level_annihilated p i a
  obtain ⟨f,hf⟩ := (initial_range (p := p) a).mpr ⟨_, h⟩
  exact ⟨_,fun j => (geometric f j).trans (by rw [hf])⟩

lemma testOne_onto (hp : 2 ≤ p) : Function.Surjective (testOne p) := by
  intro v
  have hw : ∀ i, 2 ≤ fixedBase p i := fun _ => hp
  choose x hx using geometric_terms p v
  have hc : coherent (w := fixedBase p) x := by
    intro i j
    rw [hx, hx, map_nsmul, residues_compatible v i]
  obtain ⟨f,hf⟩ := rows_surjective hw x hc
  have hz : radix (fixedBase p) ≫ f = 0 := by
    apply rows_ext hw
    intro i j
    change rows (radix (fun _ => p) ≫ f) i j = _
    rw [rows_radix, hf, hx, hx, pow_succ', mul_smul, sub_self]
    unfold rows
    rw [zero_comp, map_zero (coeff _)]
    rfl
  refine ⟨cokernel.desc _ _ hz, reduction_ext hw ?_⟩
  intro i
  apply (readLC Point).injective
  apply LocallyConstant.ext
  intro u
  change residues (testOne p (cokernel.desc _ _ hz)) i u = residues v i u
  rw [testOne_eval]
  change coeff _ (cokernel.π _ ≫ cokernel.desc _ _ hz ≫ _) 0 = _
  rw [← Category.assoc, cokernel.π_desc]
  change rows f i 0 = _
  rw [hf,hx,pow_zero,one_smul,Subsingleton.elim u PUnit.unit]

/-- Endomorphisms of the adic completion, additively, evaluated at one.
The range is the group of sections over a point, identified by completionSections. -/
def adic_end (hp : 2 ≤ p) : (Adic p ⟶ Adic p) ≃+ (Fr Point ⟶ Adic p) :=
  AddEquiv.ofBijective (testOne p) ⟨testOne_inj hp, testOne_onto hp⟩

end CondensedDeep
