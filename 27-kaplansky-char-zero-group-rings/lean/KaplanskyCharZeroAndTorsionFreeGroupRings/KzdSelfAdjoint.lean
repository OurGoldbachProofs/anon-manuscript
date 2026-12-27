import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

theorem gramNonzero {u : MonoidAlgebra K G} (h : u ≠ 0) : adjG u * u ≠ 0 := by
  intro eq
  have p := energyPos h
  rw [energy, eq] at p
  simp [traceG] at p

theorem selfAdjointReduction :
    NoZeroDivisors (MonoidAlgebra K G) ↔
    ∀ u v : MonoidAlgebra K G, adjG u = u → u * v = 0 → u = 0 ∨ v = 0 := by
  constructor
  · intro h u v _ he
    exact eq_zero_or_eq_zero_of_mul_eq_zero he
  · intro h
    constructor
    intro u v he
    by_cases hu : u = 0
    · exact .inl hu
    have r := h (adjG u * u) v (by rw [adjMul, adjTwice]) (by rw [mul_assoc, he, mul_zero])
    exact .inr (r.resolve_left (gramNonzero hu))

theorem normalReduction :
    NoZeroDivisors (MonoidAlgebra K G) ↔
    ∀ u v : MonoidAlgebra K G, adjG u * u = u * adjG u → u * v = 0 → u = 0 ∨ v = 0 := by
  refine ⟨fun _ _ _ _ h => eq_zero_or_eq_zero_of_mul_eq_zero h, ?_⟩
  intro h
  exact selfAdjointReduction.mpr fun u v e => h u v (by rw [e])

theorem projectionTrace {e : MonoidAlgebra K G} (h : e * e = e) (s : adjG e = e)
    (ne : e ≠ 0) (nt : e ≠ 1) :
    0 < RCLike.re (traceG e) ∧ RCLike.re (traceG e) < 1 ∧ RCLike.im (traceG e) = 0 := by
  have p := energyPos ne
  have q := energyPos (sub_ne_zero.mpr (Ne.symm nt))
  have t := traceReal e
  rw [energy, s, h] at p
  rw [energy, adjSub, adjOne, s, sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero,
    traceSub, traceOne, map_sub, RCLike.one_re] at q
  rw [s,h] at t
  exact ⟨p, by linarith, by rw [t, RCLike.ofReal_im]⟩

end KaplanskyCharZeroAndTorsionFreeGroupRings
