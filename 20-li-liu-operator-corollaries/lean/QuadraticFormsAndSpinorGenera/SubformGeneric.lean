import QuadraticFormsAndSpinorGenera.SubformFrame
import QuadraticFormsAndSpinorGenera.QuadraticPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! An anisotropic diagonal form over its generic quadratic splitting field. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

universe u
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {F K : Type u} [Field F] [Field K]
variable {a : ι → F} {b : κ → F}

theorem coeff_nonzero (ha : Anis a) (i : ι) : a i ≠ 0 := by
  classical
  intro he
  let x := Function.update (0 : ι → F) i 1
  have hx : diag a x = 0 := by
    rw [diag_update _ _ i rfl]
    simp [diag,he]
  have := congrFun (ha x hx) i
  simp [x] at this

theorem universal_partner [DecidableEq κ]
    (k : κ) {e : F →+* K} {t : κ → K}
    (g : Generic a b (Finset.univ.erase k) e t) (ha : Anis a) (hb : Anis b)
    (x : ι → F) (hx : x ≠ 0)
    (y : ι → K) (hy : pair (e ∘ a) (e ∘ x) y = 0)
    (hq : diag (e ∘ a) y = (diag (e ∘ b) t / e (b k)) * diag (e ∘ a) (e ∘ x)) :
    ∃ c : F, c ≠ 0 ∧ Frame a b ∅ c Finset.univ := by
  have hxq : diag a x ≠ 0 := fun h => hx (ha _ h)
  have hbk := coeff_nonzero hb k
  let c := diag a x / b k
  have hz : diag (e ∘ a) y = e c * diag (e ∘ b) t := by
    rw [hq,← map_diag,map_div₀]
    ring
  have ho : Orth (e ∘ a) (extSet e {x}) y := by
    rintro _ ⟨u,hu,rfl⟩
    rwa [show u = x from hu]
  have hf := frame_insert (U := ∅) (t := x) (b := b) (i := k) (c := c)
    (div_mul_cancel₀ _ hbk).symm (by simp [Orth]) (g.frame _ c y hz (by simpa using ho))
  rw [Finset.insert_erase (Finset.mem_univ k)] at hf
  exact ⟨c,div_ne_zero hxq hbk,hf⟩

theorem generic_nonsquare [DecidableEq κ] (k : κ)
    {e : F →+* K} {t : κ → K} (g : Generic a b (Finset.univ.erase k) e t)
    (hk : 2 ≤ Fintype.card κ) : ¬ IsSquare (-(diag (e ∘ b) t / e (b k))) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase k).card by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega)
  have ht : t k = 0 := by
    by_contra he
    exact Finset.notMem_erase k _ ((g.nz _).mp he)
  rintro ⟨z,hz⟩
  have h : diag (e ∘ b) (Function.update t k z) = 0 := by
    rw [diag_update _ _ k ht, sq, ← hz, mul_neg, Function.comp_apply, mul_div_cancel₀ _ (show e (b k) ≠ 0 from coeff_nonzero g.right k)]
    exact add_neg_cancel _
  have he := congrFun (g.right _ h) i
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1] at he
  exact (g.nz i).mpr hi he

theorem root_isotropy [DecidableEq κ] (k : κ)
    {e : F →+* K} {t : κ → K} (g : Generic a b (Finset.univ.erase k) e t)
    {E : Type u} [Field E] (f : K →+* E)
    (z : E) (hz : z^2 = f (-(diag (e ∘ b) t / e (b k)))) (hz' : z ≠ 0) :
    ¬ Anis ((f.comp e) ∘ b) := by
  have ht : (f ∘ t) k = 0 := by
    rw [Function.comp_apply, show t k = 0 by
      by_contra he
      exact Finset.notMem_erase k _ ((g.nz _).mp he), map_zero]
  have h : diag (f ∘ (e ∘ b)) (Function.update (f ∘ t) k z) = 0 := by
    rw [diag_update _ _ k ht, hz, ← map_diag, Function.comp_apply, ← map_mul,
      mul_neg, Function.comp_apply, mul_div_cancel₀ _ (show e (b k) ≠ 0 from coeff_nonzero g.right k), map_neg, add_neg_cancel]
  intro ha
  have he := congrFun (ha _ h) k
  rw [Function.update_self] at he
  exact hz' he

/-- Over the cone of the second form, hyperbolicity gives a scaled embedding
over the original field. The linear map and the represented values are explicit. -/
theorem generic_subform [NeZero (2 : F)] [DecidableEq κ] (k : κ)
    {e : F →+* K} {t : κ → K} (g : Generic a b (Finset.univ.erase k) e t)
    (ha : Anis a) (hb : Anis b) (hk : 2 ≤ Fintype.card κ)
    (x : ι → F) (hx : x ≠ 0)
    {E : Type u} [Field E] [Algebra K E] (z : E)
    (hz : z^2 = algebraMap K E (-(diag (e ∘ b) t / e (b k))))
    (basis : ∀ u : E, ∃ v w : K, u = algebraMap K E v + algebraMap K E w * z)
    (hh : Hyperbolic (diag (((algebraMap K E).comp e) ∘ a))) :
    ∃ (c : F) (T : (κ → F) →ₗ[F] (ι → F)), c ≠ 0 ∧ Function.Injective T ∧
      ∀ v, diag a (T v) = c * diag b v := by
  have := ne_two_map e
  obtain ⟨y,hy,hq⟩ := hyperbolic_pair g.left z hz basis (generic_nonsquare k g hk) hh (e ∘ x)
  obtain ⟨c,hc,hf⟩ := universal_partner k g ha hb x hx y hy hq
  obtain ⟨T,hT,he⟩ := frame_subform hb hc hf
  exact ⟨c,T,hc,hT,he⟩

/-- The generic cone extension splits off the last summand in a Witt-class
identity. If it also kills an anisotropic form, that form has at least
as many variables as the form defining the cone. -/
theorem generic_split [NeZero (2 : F)] [Nonempty ι]
    (a : ι → F) (b : κ → F) (ha : Anis a) (hb : Anis b) (hk : 2 ≤ Fintype.card κ) :
    ∃ (E : Type u) (_ : Field E) (_ : NeZero (2 : E)) (e : F →+* E),
      (¬ Anis (e ∘ b)) ∧ (Hyperbolic (diag (e ∘ a)) → Fintype.card κ ≤ Fintype.card ι) := by
  classical
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card κ by omega)
  obtain ⟨K,inst,e,t,g⟩ := generic_exists ha hb (Finset.univ.erase k)
  let d := diag (e ∘ b) t / e (b k)
  have hns : ¬ IsSquare (-d) := generic_nonsquare k g hk
  have : Fact (¬ IsSquare (-d)) := ⟨hns⟩
  let E := QuadraticAlgebra K (-d) 0
  let z : E := QuadraticAlgebra.omega
  let f := algebraMap K E
  have hz : z^2 = f (-d) := by
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have hn : z ≠ 0 := by
    intro h
    apply hns
    refine ⟨0,f.injective ?_⟩
    rw [← hz,h,zero_pow (by decide : 2 ≠ 0),zero_mul,map_zero]
  refine ⟨E,inferInstance,ne_two_map (f.comp e),f.comp e,root_isotropy k g f z hz hn,?_⟩
  intro hh
  have basis (w : E) : ∃ v u : K, w = f v + f u * z := by
    refine ⟨w.re,w.im,?_⟩
    simpa only [Algebra.smul_def, mul_one] using (QuadraticAlgebra.re_smul_add_im_smul w).symm
  have hx : (1 : ι → F) ≠ 0 := one_ne_zero
  obtain ⟨_,T,_,hi,_⟩ := generic_subform k g ha hb hk 1 hx z hz basis hh
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

end Cassels
end QuadraticFormsAndSpinorGenera
