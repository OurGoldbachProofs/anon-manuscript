import ZariskiCancellationCharZeroDimThree.ZczECoaction
import ZariskiCancellationCharZeroDimThree.ZczEInvariants
import Mathlib.RingTheory.Derivation.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem expTangent_iterate {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ)
    (n : ℕ) (a : A) :
    φ ((expTangent h)^[n] a) = Polynomial.derivative^[n] (φ a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', expTangent_intertwine h, ih,
      Function.iterate_succ_apply']

theorem expTangent_vanish {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ)
    {n : ℕ} {a : A} (hn : (φ a).natDegree < n) :
    (expTangent h)^[n] a = 0 := by
  apply expMap_injective h
  rw [expTangent_iterate, Polynomial.iterate_derivative_eq_zero hn, map_zero]

theorem expFixed_iff_tangent [HasUniqueDiv A] {φ : A →ₐ[k] Polynomial A}
    (h : IsExpMap φ) (a : A) : a ∈ expFixed φ ↔ expTangent h a = 0 := by
  refine ⟨expTangent_kills_fixed h, fun ha => ?_⟩
  have hd := expTangent_intertwine h a
  rw [ha, map_zero] at hd
  exact (expFixed_iff_natDegree h a).mpr (Polynomial.derivative_eq_zero.mp hd.symm)

theorem expTangent_nonzero [HasUniqueDiv A] {φ : A →ₐ[k] Polynomial A}
    (h : IsExpMap φ) (hn : φ ≠ Polynomial.CAlgHom) : expTangent h ≠ 0 := by
  intro he
  apply hn
  apply AlgHom.ext
  intro a
  exact (expFixed_iff_tangent h a).mpr (by rw [he]; rfl)

end ZariskiCancellationCharZeroDimThree
