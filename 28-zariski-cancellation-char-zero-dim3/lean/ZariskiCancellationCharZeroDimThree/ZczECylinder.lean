import ZariskiCancellationCharZeroDimThree.ZczEHorizontal
import ZariskiCancellationCharZeroDimThree.ZczEVertical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem ML_exp_cylinder_le :
    ML_exp k (Polynomial A) ≤ (ML_exp k A).map Polynomial.CAlgHom := by
  intro p hp
  have e := (expVertical_fixed p).mp (ML_exp_le_fixed expVertical_action hp)
  refine ⟨p.eval 0, (mem_ML_exp _).mpr ?_, e⟩
  intro φ h
  apply (expHorizontal_fixed φ _).mp
  rw [e]
  exact ML_exp_le_fixed (expHorizontal_action h) hp

theorem ML_exp_cylinder_bot (h : ML_exp k A = ⊥) : ML_exp k (Polynomial A) = ⊥ := by
  have he := ML_exp_cylinder_le (k := k) (A := A)
  rw [h, Algebra.map_bot] at he
  exact bot_unique he

theorem DK_exp_cylinder [Nontrivial A] {φ : A →ₐ[k] Polynomial A}
    (h : IsExpMap φ) (hn : φ ≠ Polynomial.CAlgHom) : DK_exp k (Polynomial A) = ⊤ := by
  have hx : Polynomial.X ∈ DK_exp k (Polynomial A) := by
    apply expFixed_le_DK (expHorizontal_action h) (expHorizontal_nonconstant hn)
    rw [mem_expFixed, expHorizontal, Polynomial.aevalTower_X]
  apply top_unique
  intro p hp
  clear hp
  induction p using Polynomial.induction_on with
  | C a =>
    apply expFixed_le_DK expVertical_action expVertical_nonconstant
    rw [expVertical_fixed, Polynomial.eval_C]
  | add _ _ hp hq => exact (DK_exp k _).add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    exact (DK_exp k _).mul_mem ih hx

theorem ML_exp_univariate (k : Type u) [CommRing k] : ML_exp k (Polynomial k) = ⊥ := by
  apply bot_unique
  intro p hp
  exact ⟨p.eval 0, (expVertical_fixed p).mp (ML_exp_le_fixed expVertical_action hp)⟩

end ZariskiCancellationCharZeroDimThree
