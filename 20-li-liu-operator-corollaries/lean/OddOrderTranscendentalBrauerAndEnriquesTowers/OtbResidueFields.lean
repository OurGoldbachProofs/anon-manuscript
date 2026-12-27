import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbZeroCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers

open Polynomial

/-- A finite residue field presentation. Coordinate generation is imposed on
the point in each chart so extending scalars cannot raise its recorded degree. -/
structure Residue where
  K : Type
  [fieldK : Field K]
  [algebraK : Algebra ℚ K]
  [finiteK : Module.Finite ℚ K]

attribute [instance] Residue.fieldK Residue.algebraK Residue.finiteK

def Residue.dim (E : Residue) := Module.finrank ℚ E.K

theorem Residue.dim_pos (E : Residue) : 0 < E.dim := Module.finrank_pos

theorem residue_root {f : ℚ[X]} (hf : Irreducible f) :
    ∃ (E : Residue) (u : E.K), E.dim = f.natDegree ∧ aeval u f = 0 ∧
      Algebra.adjoin ℚ {u} = ⊤ := by
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let _ := (AdjoinRoot.powerBasis hf.ne_zero).finite
  refine ⟨⟨AdjoinRoot f⟩, AdjoinRoot.root f, ?_, ?_, AdjoinRoot.adjoinRoot_eq_top⟩
  · exact (AdjoinRoot.powerBasis hf.ne_zero).finrank.trans
      (AdjoinRoot.powerBasis_dim hf.ne_zero)
  · exact (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self

theorem norm_power {K : Type*} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    {x : K} {a : ℚ} {m : ℕ} (h : x^m = algebraMap ℚ K a) :
    Algebra.norm ℚ x ^ m = a ^ Module.finrank ℚ K := by
  rw [← map_pow,h,Algebra.norm_algebraMap]

theorem generated_pair {E : Residue} {u : E.K} (h : Algebra.adjoin ℚ {u} = ⊤) (S : Set E.K)
    (hu : u ∈ S) : Algebra.adjoin ℚ S = ⊤ := by
  exact top_unique (h ▸ Algebra.adjoin_mono (R := ℚ) (Set.singleton_subset_iff.mpr hu) :
    ⊤ ≤ Algebra.adjoin ℚ S)

end OddOrderTranscendentalBrauerAndEnriquesTowers
end
