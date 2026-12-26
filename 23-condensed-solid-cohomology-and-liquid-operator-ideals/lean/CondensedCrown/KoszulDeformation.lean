import CondensedZenith.KoszulPower

/-! Transport of a split regular sequence through commuting perturbations.
Neither perturbation needs to commute with a division operator. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb

variable {p : ℕ} {X B Y : A}

lemma retract_complete (h : Complete p X) (s : B ⟶ X) (q : X ⟶ B) (r : s ≫ q = 𝟙 _) :
    Complete p B := by
  intro W
  constructor
  · intro u v e
    have eq : (fun i => u i ≫ s) = (fun i => v i ≫ s) := by
      apply (h W).1
      funext i
      simpa only [Preadditive.sub_comp,Preadditive.nsmul_comp] using congrArg (· ≫ s) (congrFun e i)
    funext i
    simpa only [Category.assoc,r,Category.comp_id] using congrArg (· ≫ q) (congrFun eq i)
  intro b
  obtain ⟨u,hu⟩ := (h W).2 (fun i => b i ≫ s)
  refine ⟨fun i => u i ≫ q,?_⟩
  funext i
  simpa only [Preadditive.sub_comp,Preadditive.nsmul_comp,Category.assoc,r,Category.comp_id]
    using congrArg (· ≫ q) (congrFun hu i)

def adjust (h : Complete p X) (e : X ⟶ X) : X ≅ X :=
  have i : IsIso (𝟙 X + p • e) := by
    simpa only [smul_neg,sub_neg_eq_add] using geometric h (-e)
  asIso (𝟙 _ + p • e)

lemma adjust_hom (h : Complete p X) (e : X ⟶ X) :
    (adjust h e).hom = 𝟙 X + p • e := rfl

variable {x y D : X ⟶ X} {q : X ⟶ B} {s : B ⟶ X} {t : B ⟶ B}

lemma adjust_factor (h : Complete p X) (r : x ≫ D = 𝟙 X) (a : X ⟶ X) :
    x ≫ (adjust h (D ≫ a)).hom = x + p • a := by
  rw [adjust_hom,Preadditive.comp_add,Category.comp_id,Preadditive.comp_nsmul,
    ← Category.assoc,r,Category.id_comp]

lemma deform_zero (h : Complete p X) (r : x ≫ D = 𝟙 X) (w : x ≫ q = 0) (a : X ⟶ X) :
    (x + p • a) ≫ (adjust h (D ≫ a)).inv ≫ q = 0 := by
  rw [← adjust_factor h r,Category.assoc,Iso.hom_inv_id_assoc,w]

theorem deform_exact (h : Complete p X) (r : x ≫ D = 𝟙 X)
    {w : x ≫ q = 0} (u : (ShortComplex.mk x q w).ShortExact) (a : X ⟶ X) :
    (ShortComplex.mk (x + p • a) ((adjust h (D ≫ a)).inv ≫ q) (deform_zero h r w a)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ u
  exact ShortComplex.isoMk (Iso.refl _) (adjust h (D ≫ a)) (Iso.refl _)
    (by simp [adjust_factor h r]) (by simp)

lemma conjugate (h : Complete p X) (e b y : X ⟶ X) :
    (adjust h e).hom ≫ (y + p • b) ≫ (adjust h e).inv =
      y + p • ((e ≫ y - y ≫ e + (adjust h e).hom ≫ b) ≫ (adjust h e).inv) := by
  apply (cancel_mono (adjust h e).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Preadditive.add_comp,Preadditive.nsmul_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Preadditive.comp_add,Preadditive.comp_nsmul]
  simp only [adjust_hom,Preadditive.add_comp,Preadditive.comp_add,Preadditive.nsmul_comp,
    Preadditive.comp_nsmul,Category.id_comp,Category.comp_id,smul_add,smul_sub]
  abel

lemma induced_deformation (h : Complete p X) (r : x ≫ D = 𝟙 X)
    {w : x ≫ q = 0} (u : (ShortComplex.mk x q w).ShortExact)
    (hr : s ≫ q = 𝟙 _) (hy : y ≫ q = q ≫ t)
    {a b : X ⟶ X} (hc : (x + p • a) ≫ (y + p • b) = (y + p • b) ≫ (x + p • a)) :
    ∃ c : B ⟶ B, (y + p • b) ≫ (adjust h (D ≫ a)).inv ≫ q =
      ((adjust h (D ≫ a)).inv ≫ q) ≫ (t + p • c) := by
  let e := D ≫ a
  let i := adjust h e
  let z := i.inv ≫ q
  have hz : (x + p • a) ≫ (y + p • b) ≫ z = 0 := by
    rw [← Category.assoc,hc,Category.assoc,deform_zero h r w,comp_zero]
  have : Epi q := u.epi_g
  obtain ⟨v,hv⟩ := (deform_exact h r u a).exact.desc' _ hz
  change z ≫ v = (y + p • b) ≫ z at hv
  let c := (e ≫ y - y ≫ e + i.hom ≫ b) ≫ i.inv
  have he : v = t + p • (s ≫ c ≫ q) := by
    calc
      v = s ≫ i.hom ≫ z ≫ v := by rw [show z = i.inv ≫ q by rfl,Category.assoc,
        Iso.hom_inv_id_assoc,← Category.assoc,hr,Category.id_comp]
      _ = s ≫ (y + p • c) ≫ q := by
        rw [hv,show z = i.inv ≫ q by rfl,← Category.assoc (y + _),
          ← Category.assoc i.hom,conjugate]
      _ = _ := by
        rw [Preadditive.add_comp,Preadditive.nsmul_comp,Preadditive.comp_add,
          Preadditive.comp_nsmul,hy,← Category.assoc,hr,Category.id_comp]
  exact ⟨s ≫ c ≫ q,by rw [← he]; exact hv.symm⟩

/-- A simultaneous perturbation of both generators preserves the shape
of the quotient and exactness of the Koszul resolution. -/
theorem deform_pair (h : Complete p X) (r : x ≫ D = 𝟙 X)
    {w : x ≫ q = 0} (u : (ShortComplex.mk x q w).ShortExact)
    (hr : s ≫ q = 𝟙 _) (hy : y ≫ q = q ≫ t)
    {E : B ⟶ B} {m : B ⟶ Y} {z : t ≫ m = 0} (rt : t ≫ E = 𝟙 B)
    (v : (ShortComplex.mk t m z).ShortExact)
    {a b : X ⟶ X} (hc : (x + p • a) ≫ (y + p • b) = (y + p • b) ≫ (x + p • a)) :
    ∃ f : X ⟶ Y, Resolution (x + p • a) (y + p • b) f := by
  obtain ⟨c,ac⟩ := induced_deformation h r u hr hy hc
  exact ⟨_,of_regular (deform_exact h r u a)
    (deform_exact (retract_complete h _ _ hr) rt v c) hc ac⟩

end CondensedCrown.Weierstrass
