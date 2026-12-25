import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Fixed points on the bundle of nonzero covectors with affine labels. -/
namespace ArtinCore
open Module
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}

def columns (g : V ≃ₗ[K] V) (t : Fin r → V) : Submodule K V :=
  LinearMap.range (g.toLinearMap - LinearMap.id) ⊔ Submodule.span K (Set.range t)

abbrev Bundle (K V : Type) [Field K] [AddCommGroup V] [Module K V] (r : ℕ) :=
  {φ : Dual K V // φ ≠ 0} × (Fin r → K)

def pull (g : V ≃ₗ[K] V) (φ : {φ : Dual K V // φ ≠ 0}) : {φ : Dual K V // φ ≠ 0} :=
  ⟨φ.val.comp g.symm.toLinearMap, fun h => φ.property (by
    ext v
    have hv := DFunLike.congr_fun h (g v)
    simpa using hv)⟩

def act (g : V ≃ₗ[K] V) (t : Fin r → V) (x : Bundle K V r) : Bundle K V r :=
  (pull g x.1, fun i => x.2 i + (pull g x.1).val (t i))

theorem affine_law (g h : V ≃ₗ[K] V) (t u : Fin r → V) (x : Bundle K V r) :
    act g t (act h u x) = act (h.trans g) (fun i => t i + g (u i)) x := by
  apply Prod.ext
  · rfl
  funext i
  simp only [act, pull, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_trans_apply, map_add, LinearEquiv.symm_apply_apply]
  abel

theorem dual_test (g : V ≃ₗ[K] V) (t : Fin r → V) (φ : Dual K V) :
    φ ∈ (columns g t).dualAnnihilator ↔
      (∀ v, φ (g v) = φ v) ∧ (∀ i, φ (t i) = 0) := by
  rw [columns, Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf]
  constructor
  · rintro ⟨hg, ht⟩
    refine ⟨fun v => ?_, fun i => ?_⟩
    · have hv := (Submodule.mem_dualAnnihilator φ).mp hg _ ⟨v, rfl⟩
      simpa [sub_eq_zero] using hv
    · exact (Submodule.mem_dualAnnihilator φ).mp ht _ (Submodule.subset_span
        (Set.mem_range_self i))
  · rintro ⟨hg, ht⟩
    constructor
    · rw [Submodule.mem_dualAnnihilator]
      rintro w ⟨v, rfl⟩
      simp [hg]
    · have hs : Submodule.span K (Set.range t) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro w ⟨i, rfl⟩
        exact ht i
      exact (Submodule.mem_dualAnnihilator φ).mpr (fun _ hw => hs hw)

theorem fixed_iff (g : V ≃ₗ[K] V) (t : Fin r → V) (x : Bundle K V r) :
    act g t x = x ↔ x.1.val ∈ (columns g t).dualAnnihilator := by
  rw [dual_test]
  constructor
  · intro e
    have ep : pull g x.1 = x.1 := congrArg Prod.fst e
    constructor
    · intro v
      have h := DFunLike.congr_fun (congrArg Subtype.val ep) (g v)
      simpa [pull] using h.symm
    · intro i
      have hi : x.2 i + (pull g x.1).val (t i) = x.2 i :=
        congrFun (congrArg Prod.snd e) i
      simpa [ep] using hi
  · rintro ⟨hg, ht⟩
    have ep : pull g x.1 = x.1 := by
      apply Subtype.ext
      ext v
      simpa [pull] using (hg (g.symm v)).symm
    apply Prod.ext ep
    funext i
    simp [act, ep, ht]

def fixedEquiv (g : V ≃ₗ[K] V) (t : Fin r → V) :
    {x : Bundle K V r // act g t x = x} ≃
      {φ : (columns g t).dualAnnihilator // φ ≠ 0} × (Fin r → K) where
  toFun x := (⟨⟨x.val.1.val, (fixed_iff g t _).mp x.property⟩,
    fun e => x.val.1.property (congrArg Subtype.val e)⟩, x.val.2)
  invFun y := ⟨(⟨y.1.val.val, fun e => y.1.property (Subtype.ext e)⟩, y.2),
    (fixed_iff g t _).mpr y.1.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_nonzero (W : Type) [Zero W] [Finite W] :
    Nat.card {w : W // w ≠ 0} = Nat.card W - 1 := by
  classical
  let _ := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun w : W => w = 0), Fintype.card_subtype_eq]

theorem character [Finite K] [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (t : Fin r → V) :
    Nat.card {x : Bundle K V r // act g t x = x} =
      (Nat.card K ^ (finrank K V - finrank K (columns g t)) - 1) * Nat.card K ^ r := by
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (columns g t)
  have he : finrank K V - finrank K (columns g t) =
      finrank K (columns g t).dualAnnihilator := by omega
  have _ : Finite (columns g t).dualAnnihilator := Module.finite_of_finite K
  rw [Nat.card_congr (fixedEquiv g t), Nat.card_prod, count_nonzero,
    Module.natCard_eq_pow_finrank (K := K), Nat.card_fun, Nat.card_fin, he]


/-- Division-free geometric sum, including the zero-dimensional stratum. -/
theorem lines (q d : ℕ) (hq : 1 ≤ q) :
    q ^ d - 1 = (q - 1) * ∑ i ∈ Finset.range d, q ^ i := by
  have h := geom_sum_mul_add (q - 1) d
  rw [Nat.sub_add_cancel hq, mul_comm] at h
  omega

theorem klingen [Finite K] [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (t : Fin r → V) :
    Nat.card {x : Bundle K V r // act g t x = x} =
      Nat.card K ^ r * (Nat.card K - 1) *
        ∑ i ∈ Finset.range (finrank K V - finrank K (columns g t)), Nat.card K ^ i := by
  rw [character, lines _ _ (Nat.card_pos (α := K))]
  ring

/-- Three independent constraints in a four-dimensional ambient space
are not required: the defect-two contribution is already nontrivial. -/
theorem defect_two [Finite K] [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (t : Fin r → V)
    (h : finrank K V = finrank K (columns g t) + 2) :
    Nat.card {x : Bundle K V r // act g t x = x} =
      Nat.card K ^ r * (Nat.card K - 1) * (1 + Nat.card K) := by
  rw [klingen, h, Nat.add_sub_cancel_left]
  simp [Finset.sum_range_succ]
end
end ArtinCore

#print axioms ArtinCore.affine_law
#print axioms ArtinCore.dual_test
#print axioms ArtinCore.fixed_iff
#print axioms ArtinCore.count_nonzero
#print axioms ArtinCore.character
#print axioms ArtinCore.lines
#print axioms ArtinCore.klingen
#print axioms ArtinCore.defect_two
