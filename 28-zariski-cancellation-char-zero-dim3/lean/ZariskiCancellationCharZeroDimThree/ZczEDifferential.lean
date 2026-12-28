import ZariskiCancellationCharZeroDimThree.ZczEComparison
import ZariskiCancellationCharZeroDimThree.ZczENilpotence
import ZariskiCancellationCharZeroDimThree.ZczLInvariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem expTangent_isLND {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) :
    IsLND (expTangent h) :=
  fun a => ⟨(φ a).natDegree + 1, expTangent_vanish h (Nat.lt_succ_self _)⟩

theorem expFixed_tangent_kernel [HasUniqueDiv A] {φ : A →ₐ[k] Polynomial A}
    (h : IsExpMap φ) : expFixed φ = lndKer (expTangent h) :=
  SetLike.ext fun a => expFixed_iff_tangent h a

theorem ML_le_ML_exp [HasUniqueDiv A] : ML k A ≤ ML_exp k A := by
  intro a ha
  apply (mem_ML_exp a).mpr
  intro φ h
  exact (expFixed_iff_tangent h a).mpr (mem_ML.mp ha _ (expTangent_isLND h))

theorem DK_exp_le_DK [HasUniqueDiv A] : DK_exp k A ≤ DK k A := by
  apply Algebra.adjoin_le
  rintro a ⟨φ, h, hn, ha⟩
  rw [expFixed_tangent_kernel h] at ha
  exact lndKer_le_DK (expTangent_nonzero h hn) (expTangent_isLND h) ha

theorem ML_ne_ML_exp_positive [Nontrivial k] {p : ℕ} [CharP k p] (hp : 0 < p)
    {σ : Type v} (i : σ) :
    ML k (MvPolynomial σ k) ≠ ML_exp k (MvPolynomial σ k) := by
  obtain ⟨h, hn⟩ := exp_frobenius_separation (k := k) hp i
  intro he
  apply hn
  rw [← he]
  exact mem_ML.mpr fun D _ => h D

end ZariskiCancellationCharZeroDimThree
