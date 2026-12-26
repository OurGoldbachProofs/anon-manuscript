import AlgebraicLifting.EffectiveNS.BiPrincipal
import AlgebraicLifting.EffectiveNS.BiBoundary

/-! The generator of the incidence elimination ideal over the integers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

variable {d : Degrees}

def Meets (d : Degrees) : Prop := 0 < d 0 0 * d 1 1 + d 0 1 * d 1 0

theorem meets_of_pos (hd : ∀ i j, 0 < d i j) : Meets d :=
  Nat.add_pos_left (Nat.mul_pos (hd _ _) (hd _ _)) _

/-- Forgetting the constant term of the last row leaves no relation. -/
theorem elimination_injective (hd : Meets d) (q : CoeffRing d)
    (hq : incidence d q = 0) (hk : key d 2 ∉ q.vars) : q = 0 := by
  let K := AlgebraicClosure ℚ
  let φ := Int.castRingHom K
  apply MvPolynomial.map_injective φ (by exact Int.cast_injective)
  rw [map_zero]
  apply MvPolynomial.funext
  intro c
  rw [eval_map,map_zero]
  obtain ⟨x,hx,hz⟩ := pair_meets c hd
  refine projective_vanishes hq c x hx ?_
  intro i hi
  fin_cases i
  · exact hz 0
  · exact hz 1
  exact (hk hi).elim

theorem generator_exists (hd : Meets d) :
    ∃ p, ∀ q, incidence d q = 0 ↔ p ∣ q :=
  principal_elimination (incidence d) (key d 2) (elimination_injective hd)

/-- The integral resultant, defined up to a choice of sign. -/
def resultant (d : Degrees) (hd : Meets d) : CoeffRing d :=
  Classical.choose (generator_exists hd)

theorem resultant_dvd (hd : Meets d) (q : CoeffRing d) :
    incidence d q = 0 ↔ resultant d hd ∣ q :=
  Classical.choose_spec (generator_exists hd) q

theorem incidence_resultant (hd : Meets d) : incidence d (resultant d hd) = 0 :=
  (resultant_dvd hd _).mpr dvd_rfl

theorem resultant_zero {K : Type} [Field K] [Infinite K] (hd : Meets d)
    (c : Index d → K) {x : Coord → K} (hx : Admissible x)
    (hz : ∀ i, value c i x = 0) : spec c (resultant d hd) = 0 :=
  projective_vanishes (incidence_resultant hd) c x hx (fun i _ => hz i)

theorem resultant_ker {R : Type} [CommRing R] (hd : Meets d)
    (c : Index d → R) (hz : spec c (resultant d hd) = 0) :
    RingHom.ker (incidence d) ≤ RingHom.ker (spec c) := by
  intro q hq
  obtain ⟨a,ha⟩ := (resultant_dvd hd q).mp hq
  rw [RingHom.mem_ker,ha,map_mul,hz,zero_mul]

end AlgebraicLifting.EffectiveNS.Biprojective
