import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdRational
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdDirect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G : Type*} [Group G]

theorem rationalNormal :
    NoZeroDivisors (MonoidAlgebra ℚ G) ↔
    ∀ u v : MonoidAlgebra ℚ G, adjG u * u = u * adjG u → u * v = 0 → u = 0 ∨ v = 0 := by
  refine ⟨fun _ _ _ _ h => eq_zero_or_eq_zero_of_mul_eq_zero h, ?_⟩
  intro h
  exact rationalReduction.mpr fun u v e => h u v (by rw [e])

theorem rationalIdempotentTrace {e : MonoidAlgebra ℚ G} (h : e*e=e) (ne : e ≠ 0) (nt : e ≠ 1) :
    0 < traceG e ∧ traceG e < 1 := by
  let f := MonoidAlgebra.mapRingHom G (algebraMap ℚ ℝ)
  have hf : Function.Injective f := by
    intro u v hv
    ext g
    exact (algebraMap ℚ ℝ).injective (congrArg (fun w => w.coeff g) hv)
  have p := idempotentTrace (e := f e) (by rw [← map_mul, h])
    (by rw [← map_zero f]; exact fun t => ne (hf t)) (by rw [← map_one f]; exact fun t => nt (hf t))
  have q : 0 < (↑(traceG e):ℝ) ∧ (↑(traceG e):ℝ) < 1 := ⟨p.1,p.2.1⟩
  exact_mod_cast q

theorem traceCharP {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    traceG (p • (1 : MonoidAlgebra R G)) = 0 := by
  change p • (traceG (1 : MonoidAlgebra R G)) = 0
  rw [traceOne, nsmul_eq_mul, CharP.cast_eq_zero R p, zero_mul]

end KaplanskyCharZeroAndTorsionFreeGroupRings
