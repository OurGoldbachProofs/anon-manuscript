import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdTriangular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem belowVanish {x : BinaryRing} {i : IndexP} (h : x ∈ belowP (level i)) :
    x.coeff (tip i) = 0 := by
  classical
  induction h using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j,hj,rfl⟩ := ha
    have ne : tip j ≠ tip i := fun e => hj.ne (congrArg level (tipInj e))
    simp [basisP, ne]
  | zero => rfl
  | add a b _ _ ih jh => simp [ih,jh]
  | neg a _ ih => simp [ih]

theorem topCoeff (i : IndexP) : (atom i).coeff (tip i) = 1 := by
  have h := belowVanish (i := i) (triangular i)
  simpa [basisP, sub_eq_zero] using h

theorem largerVanish (i j : IndexP) (h : level j < level i) :
    (atom j).coeff (tip i) = 0 := by
  have e := (belowP (level i)).add_mem (belowMono h.le (triangular j)) (tipBelow h)
  rw [sub_add_cancel] at e
  exact belowVanish e

theorem independentSum (s : Finset IndexP) (h : s.Nonempty) :
    ∑ i ∈ s, atom i ≠ 0 := by
  obtain ⟨i,hi,hm⟩ := s.exists_max_image level h
  intro eq
  have e := congrArg (fun x : BinaryRing => x.coeff (tip i)) eq
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at e
  rw [Finset.sum_eq_single_of_mem i hi, topCoeff] at e
  · exact one_ne_zero e
  · intro j hj ne
    exact largerVanish _ _ ((hm j hj).lt_of_ne (fun hh => ne (levelInj hh)))

end KaplanskyCharZeroAndTorsionFreeGroupRings
