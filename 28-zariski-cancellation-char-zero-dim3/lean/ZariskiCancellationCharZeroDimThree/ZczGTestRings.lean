import ZariskiCancellationCharZeroDimThree.ZczGRoundtrip

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R : Type*} [CommRing k] [CharP k 2] [CommRing R] [Algebra k R]

/-- An algebra over a ring of characteristic two is either the zero ring or
again of characteristic two. -/
theorem gupta_test_characteristic (k : Type*) [CommRing k] [CharP k 2]
    (R : Type*) [CommRing R] [Algebra k R] [Nontrivial R] : CharP R 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap k R) (CharTwo.two_eq_zero (R := k))

theorem gupta_chart_zero (m : ℕ) (r : Fin 4 → R) :
    MvPolynomial.aeval (guptaForward m r).1 (guptaEquation k m) = 0 := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    have : CharP R 2 := gupta_test_characteristic k R
    exact (gupta_zero_iff m _).mpr (gupta_forward_eqn m r)

theorem gupta_chart_injective (k : Type*) [CommRing k] [CharP k 2] (m : ℕ)
    {R : Type*} [CommRing R] [Algebra k R] :
    Function.Injective (guptaForward (R := R) m) := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact fun _ _ _ => Subsingleton.elim _ _
  | inr _ =>
    have : CharP R 2 := gupta_test_characteristic k R
    intro a b h
    exact (gupta_left m a).symm.trans
      ((congrArg (fun p => guptaBack m p.1 p.2) h).trans (gupta_left m b))

theorem gupta_chart_surjective (m : ℕ) (v : Fin 4 → R) (w : R)
    (he : MvPolynomial.aeval v (guptaEquation k m) = 0) :
    ∃ r, guptaForward m r = (v,w) := by
  refine ⟨guptaBack m v w, ?_⟩
  cases subsingleton_or_nontrivial R with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    have : CharP R 2 := gupta_test_characteristic k R
    exact gupta_right m v w ((gupta_zero_iff m v).mp he)

end ZariskiCancellationCharZeroDimThree
