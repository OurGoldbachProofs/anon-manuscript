import QuadraticFormsAndSpinorGenera.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Unrestricted representation over the polynomial ring. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] {a : ι → F}

theorem isotropic_universal [NeZero (2 : F)] (ha : ∀ i, a i ≠ 0) (h : ¬ Anis a)
    (f : F[X]) : ∃ y : ι → F[X], diag (C ∘ a) y = f := by
  classical
  unfold Anis at h
  push Not at h
  obtain ⟨x,hx,hne⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let u : ι → F := Pi.single i 1
  have hn : pair a x u ≠ 0 := by
    unfold pair
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [u,Pi.single_eq_same,mul_one]
      exact mul_ne_zero (ha _) hi
    intro j _ hji
    simp [u,hji]
  let s := 2 * pair a x u
  have hs : s ≠ 0 := mul_ne_zero (NeZero.ne _) hn
  let t := (f - C (diag a u)) * C s⁻¹
  refine ⟨fun i => t * (C ∘ x) i + 1 * (C ∘ u) i, ?_⟩
  rw [expand,← map_diag,← map_diag,← map_pair,hx,map_zero]
  have hq : C s⁻¹ * (2 * C (pair a x u)) = 1 := by
    rw [show 2 * C (pair a x u) = C s by dsimp only [s]; rw [map_mul, map_ofNat], ← map_mul, inv_mul_cancel₀ hs, map_one]
  dsimp only [t]
  linear_combination (f - C (diag a u)) * hq

theorem restrict_diag {R : Type*} [CommRing R] (a : ι → F) [DecidablePred (fun i => a i ≠ 0)]
    (e : F →+* R) (x : ι → R) :
    diag (e ∘ a) x =
      diag (e ∘ (fun i : {i // a i ≠ 0} => a i.val)) (fun i => x i.val) := by
  unfold diag
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => a i ≠ 0)]
  suffices h : ∑ i : {i // ¬ a i ≠ 0}, (e ∘ a) i.val * x i.val ^ 2 = 0 by
    rw [h, add_zero]
    rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Function.comp_apply, not_not.mp i.property, map_zero, zero_mul]

/-- Including isotropic forms and zero coefficients. -/
theorem cassels_pfister [NeZero (2 : F)] (a : ι → F) (f : F[X]) :
    (∃ x : ι → RatFunc F, diag (algebraMap F (RatFunc F) ∘ a) x =
      algebraMap F[X] (RatFunc F) f) ↔ ∃ y : ι → F[X], diag (C ∘ a) y = f := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    let b : {i // a i ≠ 0} → F := fun i => a i.val
    have hr : ∃ y, diag (C ∘ b) y = f := by
      by_cases hb : Anis b
      · rw [restrict_diag] at hx
        exact (representation hb f).mp ⟨_,hx⟩
      exact isotropic_universal (fun i => i.property) hb f
    obtain ⟨y,hy⟩ := hr
    refine ⟨fun i => if h : a i ≠ 0 then y ⟨i,h⟩ else 0,?_⟩
    rw [restrict_diag]
    rw [← hy]
    congr 1
    funext i
    exact dite_eq_left i.property
  · rintro ⟨y,rfl⟩
    exact ⟨algebraMap F[X] (RatFunc F) ∘ y,
      (map_diag (algebraMap F[X] (RatFunc F)) (C ∘ a) y).symm⟩

end Cassels
end QuadraticFormsAndSpinorGenera
