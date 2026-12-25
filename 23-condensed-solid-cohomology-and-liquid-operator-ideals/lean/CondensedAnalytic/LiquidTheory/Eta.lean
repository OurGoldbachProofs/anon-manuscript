import DerivedCondensed.Examples.IntAndProdZDerivedSolid
import CondensedAnalytic.LiquidTheory.NullSequence

/-! The *same* Dirac map intertwines the two shifts and represents the
reflection of P. We also prove the converse locality test. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open DerivedCondensed.Light DerivedCondensed.Examples LiquidNullSequence

namespace CondensedAnalytic.LiquidTheory

abbrev unitSequence : nullSeqQuotientMod ℤ ⟶ prodZLight := LiquidNullSequence.eta

def right : ProdZ ⟶ ProdZ :=
  limit.lift prodZDiagram
    (Cone.mk ProdZ (Discrete.natTrans (fun n => match n.as with
       | 0 => 0
       | k + 1 => prodπ k)))

@[simp] lemma right_zero : right ≫ prodπ 0 = 0 :=
  limit.lift_π _ (Discrete.mk 0)

@[simp] lemma right_succ (n : ℕ) : right ≫ prodπ (n + 1) = prodπ n :=
  limit.lift_π _ (Discrete.mk (n + 1))

instance right_sub_isIso : IsIso (𝟙 ProdZ - right) := prodZ_one_sub_shift_iso

theorem unitSequence_dirac (k n : ℕ) (t : Point) :
    prodCoeffs Point (freeProfinite.map (point (OnePoint.some k)) ≫
      cokernel.π base ≫ unitSequence) n t = if k = n then 1 else 0 := by
  classical
  rw [prodCoeffs_natural_apply, eta_base_coeffs, coordDelta_apply]
  simp [point]

lemma etaLift_step : freeProfinite.map step ≫ etaLift = etaLift ≫ right := by
  classical
  apply (prodCoeffs Seq).injective
  funext n
  apply LocallyConstant.ext
  intro s
  rw [prodCoeffs_natural_apply, etaLift_coeffs, prodCoeffs_apply, Category.assoc]
  cases n with
  | zero =>
    rw [right_zero, comp_zero, map_zero]
    induction s using OnePoint.rec with
    | infty => exact coordDelta_infty 0
    | coe k =>
      change coordDelta 0 (OnePoint.some (k + 1)) = 0
      rw [coordDelta_apply]
      simp
  | succ n =>
    rw [right_succ, ← prodCoeffs_apply, etaLift_coeffs]
    induction s using OnePoint.rec with
    | infty => exact (coordDelta_infty _).trans (coordDelta_infty _).symm
    | coe k =>
      change coordDelta (n + 1) (OnePoint.some (k + 1)) = coordDelta n (OnePoint.some k)
      rw [coordDelta_apply, coordDelta_apply]
      simp

theorem unitSequence_shift :
    nullSeqQuotientShift ℤ ≫ unitSequence = unitSequence ≫ right := by
  change shift ≫ eta = eta ≫ right
  apply (cancel_epi (cokernel.π base)).mp
  rw [← Category.assoc, shift, cokernel.π_desc, Category.assoc, eta_π,
    ← Category.assoc, eta_π, etaLift_step]

theorem unitSequence_intertwines :
    nullSeqSolidOp ℤ ≫ unitSequence = unitSequence ≫ (𝟙 ProdZ - right) := by
  rw [nullSeqSolidOp, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, unitSequence_shift]

theorem solid_iff_unitSequence (M : LightCondAb) :
    IsLightSolid M ↔ IsIso ((pre unitSequence).app M) := by
  constructor
  · exact fun h => LiquidNullSequence.isIso_eta h
  · intro h
    let D := 𝟙 ProdZ - right
    have hi : IsIso ((pre D).app M) :=
      inferInstanceAs (IsIso (((internalHom (C := LightCondAb)).map D.op).app M))
    have heq := congrArg (fun g : P ⟶ ProdZ => (pre g).app M) unitSequence_intertwines
    change (pre (nullSeqSolidOp ℤ ≫ unitSequence)).app M =
      (pre (unitSequence ≫ D)).app M at heq
    rw [pre_map, pre_map, NatTrans.comp_app, NatTrans.comp_app] at heq
    change IsIso ((pre (nullSeqSolidOp ℤ)).app M)
    have ht : (pre (nullSeqSolidOp ℤ)).app M =
        inv ((pre unitSequence).app M) ≫ (pre D).app M ≫ (pre unitSequence).app M := by
      apply (cancel_epi ((pre unitSequence).app M)).mp
      rw [IsIso.hom_inv_id_assoc]
      exact heq
    rw [ht]
    infer_instance

theorem unitSequence_universal {M : LightCondAb} (hM : IsLightSolid M) :
    Function.Bijective (fun f : prodZLight ⟶ M => unitSequence ≫ f) :=
  ⟨LiquidNullSequence.eta_injective hM, fun g =>
    ⟨LiquidNullSequence.sumMap hM g, LiquidNullSequence.eta_sumMap hM g⟩⟩

theorem derivedSolid_iff_unitSequence [HasDerivedCategory LightCondAb]
    (K : DerivedCategory LightCondAb) :
    IsDerivedLightSolid K ↔ ∀ n : ℤ, IsIso ((pre unitSequence).app
      ((DerivedCategory.homologyFunctor LightCondAb n).obj K)) := by
  rw [isDerivedLightSolid_iff_homology]
  exact forall_congr' fun _ => solid_iff_unitSequence _

end CondensedAnalytic.LiquidTheory
