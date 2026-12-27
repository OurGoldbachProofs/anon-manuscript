import IntegerSumProductAdelicSystems.IspDilation
import IntegerSumProductAdelicSystems.IspRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

theorem separating_grid {ι : Type*} [Finite ι] [DecidableEq ι]
    (S : Finset (MvPolynomial ι ℤ)) :
    let D := (∏ z ∈ S.offDiag, (z.1 - z.2)).totalDegree
    ∃ v : ι → ℤ, (∀ i, v i ∈ (Finset.range (D+1)).image Nat.cast) ∧
      Set.InjOn (MvPolynomial.eval v) ↑S := by
  let P := ∏ z ∈ S.offDiag, (z.1 - z.2)
  let T := (Finset.range (P.totalDegree+1)).image (fun n : ℕ => (n : ℤ))
  have hT : P.totalDegree < T.card := by
    rw [show T.card = _ from Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ)),
      Finset.card_range]
    exact Nat.lt_succ_self _
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z hz =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hz).2.2
  by_contra h
  apply hP
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => T)
    (fun i => lt_of_le_of_lt (P.degreeOf_le_totalDegree i) hT)
  intro v hv
  have hn : ¬Set.InjOn (MvPolynomial.eval v) ↑S := fun h' => h ⟨v,hv,h'⟩
  by_contra he
  apply hn
  intro x hx y hy heq
  by_contra hxy
  unfold P at he
  rw [map_prod] at he
  exact (Finset.prod_ne_zero_iff.mp he) (x,y) (Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩) (by rw [map_sub]; exact sub_eq_zero.mpr heq)

theorem polynomial_specialization {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : Finset (MvPolynomial ι ℤ)) :
    ∃ v : ι → ℤ, let f := MvPolynomial.eval v; (A.image f).card = A.card ∧
      (pairs (A.image f) (A.image f) (· + ·)).card = (pairs A A (· + ·)).card ∧
      (pairs (A.image f) (A.image f) (· * ·)).card = (pairs A A (· * ·)).card := by
  let B := pairs A A (· + ·)
  let C := pairs A A (· * ·)
  obtain ⟨v,_,hi⟩ := separating_grid (A ∪ B ∪ C)
  let f := MvPolynomial.eval v
  have transfer : ∀ (g : MvPolynomial ι ℤ → MvPolynomial ι ℤ → MvPolynomial ι ℤ)
      (r : ℤ → ℤ → ℤ), (∀ a b, f (g a b) = r (f a) (f b)) →
      pairs (A.image f) (A.image f) r = (pairs A A g).image f := by
    intro g r hg
    ext z
    simp only [mem_pairs, Finset.mem_image]
    grind
  refine ⟨v, Finset.card_image_of_injOn (hi.mono ?_), ?_, ?_⟩
  · exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · rw [transfer (· + ·) _ (map_add f)]
    exact Finset.card_image_of_injOn (hi.mono (fun _ h =>
      Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  · rw [transfer (· * ·) _ (map_mul f)]
    exact Finset.card_image_of_injOn (hi.mono (fun _ h => Finset.mem_union_right _ h))

end IntegerSumProductAdelicSystems
