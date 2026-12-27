import K3TranscendentalBrauerAndZeroCycles.CubicDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Cubic

/-- Only finitely many places contribute. The local groups model zero-cycles
modulo rational equivalence. The maps send global closed points to their
base changes, keeping the degree. -/
structure ChowData where
  S : Finset ℕ
  group : ℕ → Type
  [add : ∀ v, AddCommGroup (group v)]
  deg : ∀ v, group v →+ ℤ
  value : ∀ v, group v →+ Circle
  rational : ∀ v, Set (group v)
  point_degree : ∀ v, ∀ p ∈ rational v, deg v p = 1
  baseChange : ∀ v, Closed → group v
  preserves : ∀ v P, deg v (baseChange v P) = size P

attribute [instance] ChowData.add

namespace ChowData
variable (T : ChowData)

/-- The geometric generation statement from Lemma 2.1 of Rivera–Viray. -/
def DoubleGeneration : Prop :=
  ∀ v (x : T.group v), (2 : ℤ) • x ∈ AddSubgroup.closure (T.rational v)

/-- Reciprocity applied to the specialization at each closed point. -/
def Diagonal : Prop := ∀ P, ∑ v ∈ T.S, T.value v (T.baseChange v P) = 0

def ConstantOnPoints (b : ℕ → Circle) : Prop := ∀ v, ∀ p ∈ T.rational v, T.value v p = b v

def discrepancy (b : ℕ → Circle) (v : ℕ) : T.group v →+ Circle :=
  AddMonoidHom.mk' (fun x => T.value v x - T.deg v x • b v)
    (by intro x y; rw [map_add,map_add,add_zsmul]; abel)

theorem double_evaluation (hg : T.DoubleGeneration) {b : ℕ → Circle}
    (hb : T.ConstantOnPoints b) (v : ℕ) (x : T.group v) :
    (2 : ℤ) • T.value v x = (2 : ℤ) • T.deg v x • b v := by
  have he : AddSubgroup.closure (T.rational v) ≤ (T.discrepancy b v).ker := by
    rw [AddSubgroup.closure_le]
    intro p hp
    change T.value v p - T.deg v p • b v = 0
    rw [T.point_degree v p hp,hb v p hp,one_smul,sub_self]
  have hh : T.discrepancy b v ((2 : ℤ) • x) = 0 := he (hg v x)
  rw [map_zsmul] at hh
  change (2 : ℤ) • (T.value v x - T.deg v x • b v) = 0 at hh
  rwa [smul_sub,sub_eq_zero] at hh

theorem triple_divisor (hg : T.DoubleGeneration) (hr : T.Diagonal)
    {b : ℕ → Circle} (hb : T.ConstantOnPoints b) (hs : ∑ v ∈ T.S, b v = ↑(2/3 : ℚ))
    (P : Closed) : 3 ∣ size P := by
  have he (v : ℕ) : (2 : ℕ) • T.value v (T.baseChange v P) =
      (2 * size P) • b v := by
    have hd := T.double_evaluation hg hb v (T.baseChange v P)
    rw [T.preserves,natCast_zsmul] at hd
    simpa only [mul_smul,two_zsmul,two_nsmul] using hd
  have ht := Finset.sum_congr (s₁ := T.S) rfl (fun v _ => he v)
  rw [← Finset.smul_sum, ← Finset.smul_sum,hr P,smul_zero,hs] at ht
  have heq : (↑(2/3 : ℚ) : Circle) = fraction 3 (2 : ℕ) := by
    rw [fraction_nat]; norm_num
  rw [heq,← map_nsmul,nsmul_eq_mul,← Nat.cast_mul,fraction_nat] at ht
  have hd := (fraction_zero 3 _).mp ht.symm
  have h : Nat.Coprime 3 2 := by decide
  exact h.dvd_of_dvd_mul_left (h.dvd_of_dvd_mul_right hd)

theorem index_three (hg : T.DoubleGeneration) (hr : T.Diagonal)
    {b : ℕ → Circle} (hb : T.ConstantOnPoints b) (hs : ∑ v ∈ T.S, b v = ↑(2/3 : ℚ)) :
    index size = 3 ∧ (∀ z, (3 : ℤ) ∣ degree size z) ∧ ¬∃ z, degree size z = 1 := by
  have h := Nat.dvd_antisymm degree_three.2 (dvd_index (T.triple_divisor hg hr hb hs))
  refine ⟨h,fun z => ?_,fun he => ?_⟩
  · have hz := (exists_degree size (degree size z)).mp ⟨z,rfl⟩
    simpa [h] using hz
  · have hn := (index_one_iff size).mpr he
    omega

end ChowData

end Cubic
end K3TranscendentalBrauerAndZeroCycles
end
