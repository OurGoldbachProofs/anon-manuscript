import CondensedAnalytic.LiquidTheory.TailMap

/-! At a binary sequence the one-coordinate difference is a single
Dirac atom, even with a compact family of parameters. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ

def mask : S ⊗ Cube ⟶ S :=
  CompHausLike.ofHom _ ⟨seqFun (fun n x => if x n then OnePoint.some n else OnePoint.infty)
    OnePoint.infty, by
      refine continuous_seqFun_infty (fun n (x : ℕ → Bool) =>
        if x n then OnePoint.some n else OnePoint.infty) ?_ ?_
      · intro n
        exact (continuous_of_discreteTopology (f := fun b : Bool =>
          if b then OnePoint.some n else OnePoint.infty)).comp (continuous_apply n)
      · refine fun b => ⟨b, fun n h x k he => ?_⟩
        split at he
        · exact (OnePoint.coe_injective he) ▸ h
        · exact (OnePoint.infty_ne_coe k he).elim⟩

lemma mask_value (i : ℕ) (x : Cube) :
    mask (OnePoint.some i,x) = if x i then OnePoint.some i else OnePoint.infty := rfl

theorem diagonal_cube : test code ≫ diagonal = Atoms.atom mask ≫ eta := by
  classical
  apply coeff_ext
  intro j x
  rw [diagonal_eval, cube_coeff]
  change _ = Atoms.read x j (Atoms.atom mask ≫ eta)
  rw [Atoms.read_atom, coordDelta_apply]
  rcases x with ⟨s,b⟩
  induction s using OnePoint.rec with
  | infty =>
    change (if (OnePoint.infty : S) = OnePoint.some j then 1 else 0) *
      (if b j then (1 : ℤ) else 0) = if (OnePoint.infty : S) = OnePoint.some j then 1 else 0
    simp
  | coe i =>
    rw [mask_value]
    by_cases he : i = j
    · subst i
      cases h : b j <;> simp [h]
    · cases b i <;> simp [he]

lemma tail_cube : test code ≫ tail ≫ quotientMap = 0 := by
  rw [← Category.assoc, test_tail]
  apply bounded_zero _ 1
  intro j x
  rw [cut_eval, cube_coeff]
  rcases x with ⟨s,b⟩
  change |before j s * (if b j then (1 : ℤ) else 0)| ≤ 1
  induction s using OnePoint.rec with
  | infty => rw [before_inf, zero_mul]; norm_num
  | coe i => rw [before_nat]; split_ifs <;> norm_num

def clip : S ⊗ S ⟶ S := diracTailMap (𝟙 S) ≫ seqFst S

theorem tail_dirac : test etaLift ≫ tail = Atoms.atom clip ≫ eta := by
  classical
  apply coeff_ext
  intro j x
  rw [test_tail, cut_eval, etaLift_coeffs]
  change _ = Atoms.read x j (Atoms.atom clip ≫ eta)
  rw [Atoms.read_atom]
  rcases x with ⟨s,t⟩
  change before j s * coordDelta j t = _
  induction s using OnePoint.rec with
  | infty =>
    rw [before_inf, zero_mul]
    exact (ite_eq_right (OnePoint.infty_ne_coe j)).symm
  | coe i =>
    rw [before_nat, coordDelta_apply]
    change _ = if clipFrom i t = OnePoint.some j then 1 else 0
    induction t using OnePoint.rec with
    | infty => simp [clipFrom]
    | coe k =>
      by_cases h : k = j
      · subst k; by_cases hl : i ≤ j <;> simp [clipFrom, hl]
      · by_cases hl : i ≤ k <;> simp [clipFrom, hl, h]

lemma test_epi {T : LightProfinite.{0}} {A : LightCondAb} (a : Fr T ⟶ A) [Epi a] :
    Epi (test a) :=
  have : Epi (P ◁ a) := (tensorLeft P).map_epi a
  epi_comp (sectionProjection T) (P ◁ a)

lemma tail_restrict : P ◁ incl ≫ tail ≫ quotientMap = 0 := by
  have := test_epi cover
  apply (cancel_epi (test cover)).mp
  rw [← Category.assoc, test_map, cover_incl, comp_zero, tail_cube]

def boundedTail : P ⊗ Bdd ⟶ Bdd :=
  kernel.lift quotientMap (P ◁ incl ≫ tail) (by rw [Category.assoc, tail_restrict])

@[reassoc]
lemma boundedTail_incl : boundedTail ≫ incl = P ◁ incl ≫ tail :=
  kernel.lift_ι _ _ _

lemma boundedTail_head : head Bdd ≫ boundedTail = 𝟙 Bdd := by
  apply (cancel_mono incl).mp
  rw [Category.assoc, boundedTail_incl, ← head_natural_assoc, head_tail,
    Category.comp_id, Category.id_comp]

end CondensedAnalytic.LiquidTheory.Dirac
