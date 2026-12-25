import TwistCompatibility.Elliptic.Character.Expansion

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Finset
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Field K] (D : System ι ο K)

def bottomSpace : Submodule K (ι → K) where
  carrier := {x | ∀ i, D.e i ≠ 0 → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    exact (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (zero_add _)
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

/-- Directions that preserve both outputs and the inputs to the bottomSpace equations. -/
def motion : Submodule K (ι → K) := D.bottomSpace ⊓ LinearMap.ker D.R.mulVecLin

theorem lower_vanish (x : D.motion) (i : ι) (hi : D.e i = 0) :
    (D.W *ᵥ x.val) i = 0 := by
  refine sum_eq_zero fun j _ => ?_
  change D.W i j * x.val j = 0
  by_cases h : D.e j = 0
  · rw [D.lower i j hi h, zero_mul]
  · rw [x.property.1 j h, mul_zero]

theorem translated (x y : ι → K) (u v : D.motion) :
    D.accepts (x + u.val) (y + v.val) ↔ D.accepts x y := by
  have hu : D.R *ᵥ u.val = 0 := u.property.2
  have hv : D.R *ᵥ v.val = 0 := v.property.2
  simp only [accepts, mulVec_add, hu, hv, add_zero, Pi.add_apply]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [D.lower_vanish u i hi, D.lower_vanish v i hi, add_zero, add_zero]

theorem matrixSymmetric (t : ι → K) : (D.M t)ᵀ = D.M t := by
  simp only [M, transpose_add, transpose_transpose, diagonal_transpose]
  rw [add_comm _ (diagonal t * D.W)]

theorem lower_mixed (t : ι → K) (u v : D.motion) :
    v.val ⬝ᵥ (D.M t *ᵥ u.val) = 0 := by
  simp only [M, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, ← mulVec_mulVec]
  have h (a b : D.motion) : a.val ⬝ᵥ (diagonal t *ᵥ (D.W *ᵥ b.val)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : D.e i = 0
    · rw [mulVec_diagonal, D.lower_vanish b i hi, mul_zero, mul_zero]
    · rw [a.property.1 i hi, zero_mul]
  rw [h,h,add_zero,zero_add]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : D.e i = 0
  · rw [mulVec_diagonal, hi, zero_mul, zero_mul, mul_zero]
  · rw [v.property.1 i hi, zero_mul]

theorem translate_phase (t s x y : ι → K) (u v : D.motion) :
    D.bilinearPhase t s (x+u.val) (y+v.val) =
      D.bilinearPhase t s x y + u.val ⬝ᵥ (D.M t *ᵥ y + D.dx t s) +
        v.val ⬝ᵥ (D.M t *ᵥ x + D.dy t s) := by
  have ht : y ⬝ᵥ (D.M t *ᵥ u.val) = u.val ⬝ᵥ (D.M t *ᵥ y) := by
    rw [← dotProduct_transpose_mulVec, D.matrixSymmetric t]
  simp only [bilinearPhase, fx, gy, mulVec_add, add_dotProduct, dotProduct_add, ht,
    D.lower_mixed t u v]
  abel

/-- The annihilator of the allowed shifts on the bottomSpace coordinates is exactly
the span of the output equations restricted to these coordinates. -/
theorem multipliers [Fintype ο] (z : ι → K) (hz : ∀ w : D.motion, w.val ⬝ᵥ z = 0) :
    ∃ v : ο → K, ∀ i, D.e i = 0 → (D.Rᵀ *ᵥ v) i = z i := by
  let φ : D.bottomSpace →ₗ[K] K :=
    { toFun := fun x => x.val ⬝ᵥ z
      map_add' := fun x y => add_dotProduct x.val y.val z
      map_smul' := fun a x => smul_dotProduct a x.val z }
  let L : ο → D.bottomSpace →ₗ[K] K := fun j =>
    (LinearMap.proj j).comp (D.R.mulVecLin.comp D.bottomSpace.subtype)
  have hk : ⨅ j, LinearMap.ker (L j) ≤ LinearMap.ker φ := by
    intro x hx
    have hw : D.R *ᵥ x.val = 0 := funext fun j => (Submodule.mem_iInf _).mp hx j
    exact hz ⟨x.val,x.property,hw⟩
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨v,fun i hi => ?_⟩
  have hm : Pi.single i (1 : K) ∈ D.bottomSpace := by
    intro j hj
    have he : j ≠ i := by intro h; exact hj (h.symm ▸ hi)
    simp [he]
  let w : D.bottomSpace := ⟨Pi.single i 1, hm⟩
  have e := congrArg (fun f : D.bottomSpace →ₗ[K] K => f w) hv
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
  change v ⬝ᵥ (D.R *ᵥ w.val) = w.val ⬝ᵥ z at e
  rw [← dotProduct_transpose_mulVec, show w.val = Pi.single i 1 from rfl,
    single_dotProduct, single_dotProduct, one_mul, one_mul] at e
  exact e

end TwistCompatibility.Elliptic.Phase.System
