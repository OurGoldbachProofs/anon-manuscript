import CondensedCrown.KoszulRegular
import CondensedFrontier.Grid

/-! Finite monomial staircases with arbitrary column lengths. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {d p : ℕ} {T : A}

abbrev Cell (h : Fin d → ℕ) := Σ i : Fin d, Fin (h i)

def coefficient (p : ℕ) {h : Fin d → ℕ} (c : Cell h) : plane p ⟶ Adic p :=
  coord (series p) c.1.val ≫ coord (Adic p) c.2.val

def monomialIn (p : ℕ) {h : Fin d → ℕ} (c : Cell h) : Adic p ⟶ plane p :=
  single (Adic p) c.2.val ≫ single (series p) c.1.val

lemma detour (X : A) (n : ℕ) :
    single X 0 ≫ shiftIter X n = single X n := by
  induction n with
  | zero => rw [shiftIter,Category.comp_id]
  | succ n ih => rw [shiftIter,← Category.assoc,ih,single_shift]

def corner (p : ℕ) (h : Fin d → ℕ) (i : Fin d) : plane p ⟶ plane p :=
  xShift p i.val ≫ yShift p (h i)

def boundary (p : ℕ) (h : Fin d → ℕ) : (plane p ⊞ block (plane p) d) ⟶ plane p :=
  biprod.desc (xShift p d) (biproduct.desc (f := windows (plane p) d) (corner p h))

lemma boundary_zero (h : Fin d → ℕ) (u : plane p ⟶ T) :
    boundary p h ≫ u = 0 ↔ xShift p d ≫ u = 0 ∧ ∀ i, corner p h i ≫ u = 0 := by
  constructor
  · intro hu
    refine ⟨?_,fun i => ?_⟩
    · simpa only [boundary,← Category.assoc,biprod.inl_desc,comp_zero] using
        congrArg ((biprod.inl : plane p ⟶ plane p ⊞ block (plane p) d) ≫ ·) hu
    have hv := congrArg ((biprod.inr : block (plane p) d ⟶ plane p ⊞ block (plane p) d) ≫ ·) hu
    simpa only [boundary,← Category.assoc,biprod.inr_desc,biproduct.ι_desc,comp_zero] using
      congrArg (biproduct.ι (windows (plane p) d) i ≫ ·) hv
  rintro ⟨hu,hv⟩
  apply biprod.hom_ext'
  · rw [← Category.assoc,boundary,biprod.inl_desc,hu,comp_zero]
  rw [← Category.assoc,boundary,biprod.inr_desc,comp_zero]
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc,biproduct.ι_desc,hv,comp_zero]

lemma grid_zero {h : Fin d → ℕ} (u : plane p ⟶ T)
    (hu : boundary p h ≫ u = 0) (hz : ∀ c : Cell h, monomialIn p c ≫ u = 0) : u = 0 := by
  obtain ⟨hx,hy⟩ := (boundary_zero h u).mp hu
  apply truncated_zero u hx
  intro i hi
  let j : Fin d := ⟨i,hi⟩
  have : single (series p) 0 ≫ corner p h j ≫ u = 0 := by rw [hy,comp_zero]
  rw [corner,xShift,yShift,← Category.assoc,← Category.assoc,detour,single_power] at this
  apply truncated_zero _ (k := h j)
  · rw [← Category.assoc]
    exact this
  intro k hk
  rw [← Category.assoc]
  exact hz ⟨j,⟨k,hk⟩⟩

lemma corner_kills {h : Fin d → ℕ} (hh : Antitone h) (p : ℕ) (i : Fin d) (c : Cell h) :
    corner p h i ≫ coefficient p c = 0 := by
  unfold corner coefficient xShift yShift
  by_cases hi : i ≤ c.1
  · rw [Category.assoc,← Category.assoc (powerFunctor.map _),power_coord,Category.assoc,
      shiftIter_zero (c.2.isLt.trans_le (hh hi)),comp_zero,comp_zero]
  rw [shift_natural,Category.assoc,← Category.assoc (shiftIter _ _),
    shiftIter_zero (show c.1.val < i.val from lt_of_not_ge hi),zero_comp,comp_zero]

def numbering (h : Fin d → ℕ) : Cell h ≃ Fin (∑ i, h i) :=
  Fintype.equivFinOfCardEq (by simp [Cell])

def staircase (p : ℕ) (h : Fin d → ℕ) : plane p ⟶ block (Adic p) (∑ i, h i) :=
  biproduct.lift (f := windows (Adic p) (∑ i, h i)) fun j =>
    coefficient p ((numbering h).symm j)

lemma annihilate {h : Fin d → ℕ} (hh : Antitone h) (p : ℕ) :
    boundary p h ≫ staircase p h = 0 := by
  apply (boundary_zero h _).mpr
  constructor
  · apply biproduct.hom_ext
    intro i
    rw [Category.assoc,staircase,biproduct.lift_π,coefficient,xShift,← Category.assoc,
      shiftIter_zero ((numbering h).symm i).1.isLt,zero_comp,zero_comp]
  intro i
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc,staircase,biproduct.lift_π,corner_kills hh,zero_comp]

lemma off_cell (p : ℕ) {h : Fin d → ℕ} (a b : Cell h) (hab : a ≠ b) :
    monomialIn p a ≫ coefficient p b = 0 := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  simp only [monomialIn,coefficient,Category.assoc]
  rw [← Category.assoc (single (series p) _),single_coord]
  by_cases e : i = k
  · subst k
    have he : j.val ≠ l.val := fun t => hab (by rw [Fin.ext t])
    rw [ite_eq_left rfl,Category.id_comp,single_coord,ite_eq_right he]
  rw [ite_eq_right (fun t => e (Fin.ext t)),zero_comp,comp_zero]

lemma cell_read (p : ℕ) {h : Fin d → ℕ} (a : Cell h) :
    monomialIn p a ≫ staircase p h = biproduct.ι (windows (Adic p) (∑ i, h i)) (numbering h a) := by
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc,staircase,biproduct.lift_π]
  by_cases hj : numbering h a = j
  · subst j
    rw [biproduct.ι_π_self,Equiv.symm_apply_apply,monomialIn,coefficient,Category.assoc,
      ← Category.assoc (single (series p) _),single_coord,ite_eq_left rfl,
      Category.id_comp,single_coord,ite_eq_left rfl]
  rw [biproduct.ι_π,dite_eq_right hj,off_cell _ _ _ (fun h' => hj (by rw [h',Equiv.apply_symm_apply]))]

lemma stair_epi (p : ℕ) (h : Fin d → ℕ) : Epi (staircase p h) := by
  apply Preadditive.epi_of_cancel_zero
  intro V g hg
  apply biproduct.hom_ext'
  intro i
  obtain ⟨c,rfl⟩ := (numbering h).surjective i
  rw [← cell_read,Category.assoc,hg,comp_zero,comp_zero]

theorem stair_exact {h : Fin d → ℕ} (hh : Antitone h) (p : ℕ) :
    (ShortComplex.mk (boundary p h) (staircase p h) (annihilate hh p)).Exact := by
  apply exact_of_desc
  intro V f hf
  let g := biproduct.desc (f := windows (Adic p) (∑ i, h i))
    fun i => monomialIn p ((numbering h).symm i) ≫ f
  refine ⟨g,sub_eq_zero.mp ?_⟩
  apply grid_zero (h := h)
  · rw [Preadditive.comp_sub,hf,← Category.assoc,annihilate hh,zero_comp,sub_zero]
  intro c
  rw [Preadditive.comp_sub,← Category.assoc,cell_read]
  unfold g
  rw [biproduct.ι_desc,Equiv.symm_apply_apply,sub_self]

end CondensedCrown.Weierstrass
