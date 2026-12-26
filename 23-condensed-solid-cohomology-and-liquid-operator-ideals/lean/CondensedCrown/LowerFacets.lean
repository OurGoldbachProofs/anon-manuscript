import CondensedCrown.LowerTransport

noncomputable section
open Finset Matrix CondensedZenith.Anisotropic CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
namespace CondensedCrown.Tuned

variable {w x y : Vec} {P : Mat} {q : ℝ}

/-- Test arbitrary linear bounds with a new charge on the first factor. -/
lemma along (x : Vec) (w : Vec) (P : Mat) (q : ℝ) (y : Vec)
    (h : ∀ t, 0 < t → probe P (layer x t) y ≤ q * sizeAt w (layer x t) y) :
    probe P x y ≤ q * sizeAt w x y := by
  let a (i : I) := ∑ j, P i j * y j
  let b (i : I) := q * w i * (∑ j, w j * |y j|)
  have eq (u : Vec) : probe P u y = ∑ i, a i * u i := by
    refine sum_congr rfl fun i _ => ?_
    rw [show a i = ∑ j, P i j * y j from rfl,Finset.sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hs (u : Vec) : q * sizeAt w u y = ∑ i, b i * |u i| := by
    rw [sizeAt,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by unfold b; ring
  simp only [eq,hs] at h ⊢
  exact liftLayer x a b h

/-- Reuse the old mask geometry with an arbitrary cost vector. -/
lemma primitive {S : Vec → Prop}
    (h : ∀ u, atomRay S u → |probe P u y| ≤ q * sizeAt w u y) (hx : S x) :
    |probe P x y| ≤ q * sizeAt w x y := by
  suffices ∀ u, admitted S u → |probe P u y| ≤ q * sizeAt w u y from this x (.inl hx)
  intro u hu
  induction u using WellFounded.induction
      (measure (fun a : Vec => (active a).card)).wf with
  | h a ih =>
    by_cases hz : a = 0
    · simp [hz,probe,sizeAt]
    by_cases hf : partitioned S a
    · obtain ⟨b,c,hb,hc,hb',hc',he,ea⟩ := hf
      subst a
      have h₁ := ih b (card_lt_card (smallerAxes he hc)) hb'
      have h₂ := ih c (card_lt_card (smallerAxes (fun i => (he i).symm) hb)
        |>.trans_eq (congrArg (fun d => (active d).card) (add_comm c b))) hc'
      have e (i : I) : |b i + c i| = |b i| + |c i| := by
        rcases he i with h₀|h₀ <;> simp [h₀]
      have hp : probe P (b+c) y = probe P b y + probe P c y := by
        simp [probe,add_mul,mul_add,sum_add_distrib]
      rw [hp]
      apply (abs_add_le _ _).trans
      simpa only [sizeAt,Pi.add_apply,e,mul_add,sum_add_distrib,add_mul] using add_le_add h₁ h₂
    rcases chooseSign a with ho|ho
    · exact h a ⟨hz,ho,hu,hf⟩
    have hn : ¬ partitioned S (-a) := by
      rintro ⟨b,c,hb,hc,hb',hc',hd,hh⟩
      apply hf
      refine ⟨-b,-c,neg_ne_zero.mpr hb,neg_ne_zero.mpr hc,?_,?_,?_,?_⟩
      · simpa [admitted,or_comm] using hb'
      · simpa [admitted,or_comm] using hc'
      · simpa [disjointAxes] using hd
      rw [← neg_add,← hh,neg_neg]
    have ha := h (-a) ⟨neg_ne_zero.mpr hz,ho,by simpa [admitted,or_comm] using hu,hn⟩
    simpa [probe,sizeAt,sum_neg_distrib] using ha

lemma swap (w x y : Vec) : sizeAt w x y = sizeAt w y x := mul_comm _ _

theorem rectangle {X Y : Vec → Prop}
    (hx : ∀ t, 0 < t → X (layer x t)) (hy : ∀ t, 0 < t → Y (layer y t))
    (h : ∀ a b, atomRay X a → atomRay Y b → |probe P a b| ≤ q * sizeAt w a b) :
    probe P x y ≤ q * sizeAt w x y := by
  apply along
  intro s hs
  rw [probeSwap,swap]
  apply along
  intro t ht
  refine (le_abs_self _).trans (primitive ?_ (hy t ht))
  intro b hb
  rw [probeSwap,transpose_transpose,swap]
  exact primitive (fun a ha => h a b ha hb) (hx s hs)

end CondensedCrown.Tuned
