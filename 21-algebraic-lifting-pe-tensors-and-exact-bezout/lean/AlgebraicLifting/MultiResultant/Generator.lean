import AlgebraicLifting.EffectiveNS.BiPrincipal
import AlgebraicLifting.MultiResultant.Boundary

/-! The generator of the incidence elimination ideal over the integers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open scoped Classical

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

/-- Forgetting the constant term of the last row leaves no relation. -/
theorem elimination_injective (hd : Meets τ d) (q : CoeffRing τ d)
    (hq : incidence τ d q = 0) (hk : key τ d none ∉ q.vars) : q = 0 := by
  let K := AlgebraicClosure ℚ
  let φ := Int.castRingHom K
  apply MvPolynomial.map_injective φ (by exact Int.cast_injective)
  rw [map_zero]
  apply MvPolynomial.funext
  intro c
  rw [eval_map,map_zero]
  obtain ⟨x,hx,hz⟩ := system_meets c hd
  refine projective_vanishes hq c x hx ?_
  intro i hi
  cases i with
  | some j => exact hz j
  | none => exact (hk hi).elim

theorem generator_exists (hd : Meets τ d) :
    ∃ p, ∀ q, incidence τ d q = 0 ↔ p ∣ q :=
  EffectiveNS.Biprojective.principal_elimination (incidence τ d) (key τ d none) (elimination_injective hd)

/-- The integral resultant, defined up to a choice of sign. -/
def resultant (τ : ι → β) (d : Option ι → β → ℕ) (hd : Meets τ d) : CoeffRing τ d :=
  Classical.choose (generator_exists hd)

theorem resultant_dvd (hd : Meets τ d) (q : CoeffRing τ d) :
    incidence τ d q = 0 ↔ resultant τ d hd ∣ q :=
  Classical.choose_spec (generator_exists hd) q

theorem incidence_resultant (hd : Meets τ d) : incidence τ d (resultant τ d hd) = 0 :=
  (resultant_dvd hd _).mpr dvd_rfl

theorem resultant_zero {K : Type} [Field K] [Infinite K] (hd : Meets τ d)
    (c : Index τ d → K) {x : β ⊕ ι → K} (hx : Admissible τ x)
    (hz : ∀ i, value c i x = 0) : spec c (resultant τ d hd) = 0 :=
  projective_vanishes (incidence_resultant hd) c x hx (fun i _ => hz i)

theorem resultant_ker {R : Type} [CommRing R] (hd : Meets τ d)
    (c : Index τ d → R) (hz : spec c (resultant τ d hd) = 0) :
    RingHom.ker (incidence τ d) ≤ RingHom.ker (spec c) := by
  intro q hq
  obtain ⟨a,ha⟩ := (resultant_dvd hd q).mp hq
  rw [RingHom.mem_ker,ha,map_mul,hz,zero_mul]

end AlgebraicLifting.MultiResultant
