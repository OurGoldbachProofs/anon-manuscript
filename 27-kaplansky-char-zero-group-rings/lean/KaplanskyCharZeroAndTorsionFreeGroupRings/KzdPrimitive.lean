import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdJet
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G : Type*} [Group G]

noncomputable def redAt (G : Type*) [Group G] (p : ℕ) :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))

theorem redCoeff (p : ℕ) (a : MonoidAlgebra ℤ G) (g : G) :
    (redAt G p a).coeff g = (a.coeff g : ZMod p) := rfl

theorem redSurjective (p : ℕ) : Function.Surjective (redAt G p) := by
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,map_add _ _ _⟩
  | single g r =>
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective r
    exact ⟨MonoidAlgebra.single g k, MonoidAlgebra.mapRingHom_single _ _ _⟩

omit [Group G] in
theorem intScale (n : ℕ) (a : MonoidAlgebra ℤ G) (g : G) :
    (n • a).coeff g = n * a.coeff g := by
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  rfl

omit [Group G] in
theorem scaleCancel : HasUniqueDiv (MonoidAlgebra ℤ G) := by
  constructor
  intro n hn a b h
  ext g
  exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
    ((intScale n a g).symm.trans ((congrArg (fun u => u.coeff g) h).trans (intScale n b g)))

theorem redKernel {a : MonoidAlgebra ℤ G} {p : ℕ} (h : redAt G p a = 0) :
    ∃ b : MonoidAlgebra ℤ G, a = p • b := by
  let b : MonoidAlgebra ℤ G := .ofCoeff
    (a.coeff.mapRange (fun t => t / (p:ℤ)) (by simp))
  refine ⟨b,?_⟩
  ext g
  have z : (a.coeff g : ZMod p) = 0 := by rw [← redCoeff, h]; rfl
  rw [intScale]
  exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)).symm

theorem primitiveAt {a : MonoidAlgebra ℤ G} (ha : a ≠ 0) {p : ℕ} (hp : 1 < p) :
    ∃ b : MonoidAlgebra ℤ G, ∃ n : ℕ, n ≠ 0 ∧ a = n • b ∧ redAt G p b ≠ 0 := by
  obtain ⟨g,hg⟩ := Finsupp.support_nonempty_iff.mpr (mt MonoidAlgebra.coeff_eq_zero.mp ha)
  replace hg := Finsupp.mem_support_iff.mp hg
  clear ha
  induction a using (measure (fun a : MonoidAlgebra ℤ G => (a.coeff g).natAbs)).wf.induction with
  | h a ih =>
    by_cases eq : redAt G p a = 0
    · obtain ⟨b,rfl⟩ := redKernel eq
      rw [intScale] at hg
      have nz : b.coeff g ≠ 0 := right_ne_zero_of_mul hg
      have lt : (b.coeff g).natAbs < ((p • b).coeff g).natAbs := by
        rw [intScale, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr nz) hp
      obtain ⟨c,n,hn,bc,cn⟩ := ih b lt nz
      exact ⟨c,p*n,Nat.mul_ne_zero (by omega) hn,by rw [bc, mul_smul],cn⟩
    · exact ⟨a,1,one_ne_zero,(one_smul _ a).symm,eq⟩

end KaplanskyCharZeroAndTorsionFreeGroupRings
