import KugaSatakeCliffordLifting.KscFiveVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
variable [CharZero K]

theorem fourStep (E : Orthogonal Q 4) (u : (CliffordAlgebra Q)ˣ) (hu : normalizes u)
    (S : Finset (Fin 5)) (i : Fin 5) (hi : i ∉ S) (hr : (4 : Fin 5) ∉ insert i S)
    (hs : ∀ j ∈ S, u.val * ι Q (E.b j) = ι Q (E.b j) * u.val) :
    ∃ g ∈ lipschitzGroup Q, g.val ∈ even Q ∧ ∀ j ∈ insert i S, (g*u).val * ι Q (E.b j) =
      ι Q (E.b j) * (g*u).val := by
  obtain ⟨w,hw⟩ := hu (E.b i)
  have he := transportedSquare u hw
  have hm (j) (hj : j ∈ S) : Q.IsOrtho (E.b i) (E.b j) :=
    E.orth _ _ (by rintro rfl; contradiction)
  have hp (j) (hj : j ∈ S) := transportedPerp u hw (hs j hj) (hm j hj)
  have eq : ι Q w * ι Q w = ι Q (E.b i) * ι Q (E.b i) := by rw [ι_sq_scalar,ι_sq_scalar,he]
  have finish (g : (CliffordAlgebra Q)ˣ) (hg : g ∈ lipschitzGroup Q)
      (hg' : g.val ∈ even Q)
      (eg : g.val * ι Q w = ι Q (E.b i) * g.val)
      (cg : ∀ j ∈ S, g.val * ι Q (E.b j) = ι Q (E.b j) * g.val) :
      ∃ g ∈ lipschitzGroup Q, g.val ∈ even Q ∧ ∀ j ∈ insert i S, (g*u).val * ι Q (E.b j) =
        ι Q (E.b j) * (g*u).val := by
    refine ⟨g,hg,hg',fun j hj => ?_⟩
    rw [Units.val_mul,mul_assoc]
    rcases Finset.mem_insert.mp hj with rfl|h
    · rw [hw,← mul_assoc,eg,mul_assoc]
    · rw [hs j h,← mul_assoc,cg _ h,mul_assoc]
  by_cases h : Q (w+E.b i) = 0
  · have hn : Q (w-E.b i) ≠ 0 := by
      have par := Q.polar_neg_right w (E.b i)
      unfold QuadraticMap.polar at par
      rw [← sub_eq_add_neg, Q.map_neg,he,h] at par
      intro ht
      rw [ht] at par
      exact E.regular i (by linear_combination -par/4)
    let z := vu _ (E.regular 4)
    have hz : z ∈ lipschitzGroup Q := vectorIn _ _
    have ez (j) (hj : j ∈ insert i S) : z.val * ι Q (E.b j) = -(ι Q (E.b j) * z.val) :=
      ι_mul_ι_comm_of_isOrtho (E.orth 4 j (by rintro rfl; contradiction))
    refine finish (z * vu _ hn) (mul_mem hz (vectorIn _ hn)) (pair Q (E.b 4) (w-E.b i)).property ?_ ?_
    · have e : ι Q (w-E.b i) * ι Q w = -(ι Q (E.b i) * ι Q (w-E.b i)) := by
        rw [map_sub,sub_mul,mul_sub,eq,neg_sub]
      change z.val * ι Q (w-E.b i) * ι Q w = ι Q (E.b i) * (z.val * ι Q (w-E.b i))
      rw [mul_assoc,e,mul_neg,← mul_assoc,ez i (Finset.mem_insert_self _ _),neg_mul,neg_neg,mul_assoc]
    · intro j hj
      apply Commute.eq
      refine antiCommute (ez j (Finset.mem_insert_of_mem hj)) (show ι Q (w-E.b i) * ι Q (E.b j) = -(ι Q (E.b j) * ι Q (w-E.b i)) from ?_)
      rw [map_sub,sub_mul,mul_sub,ι_mul_ι_comm_of_isOrtho (hp j hj),
        ι_mul_ι_comm_of_isOrtho (hm j hj),neg_sub_neg,neg_sub]
  · refine finish (vu (E.b i) (E.regular i) * vu _ h)
      (mul_mem (vectorIn _ _) (vectorIn _ _)) (pair Q (E.b i) (w+E.b i)).property ?_ ?_
    · change ι Q (E.b i) * ι Q (w+E.b i) * ι Q w = ι Q (E.b i) * (ι Q (E.b i) * ι Q (w+E.b i))
      rw [mul_assoc,map_add,add_mul,eq,add_comm (ι Q (E.b i) * ι Q (E.b i)),mul_add (ι Q (E.b i)) (ι Q w)]
    · intro j hj
      refine (antiCommute (ι_mul_ι_comm_of_isOrtho (hm j hj))
        (show ι Q (w+E.b i) * ι Q (E.b j) = -(ι Q (E.b j) * ι Q (w+E.b i)) from ?_)).eq
      rw [map_add,add_mul,mul_add,ι_mul_ι_comm_of_isOrtho (hp j hj),
        ι_mul_ι_comm_of_isOrtho (hm j hj),neg_add]

theorem fixFour (E : Orthogonal Q 4) (u : (CliffordAlgebra Q)ˣ) (hu : normalizes u)
    (S : Finset (Fin 5)) (hr : 4 ∉ S) :
    ∃ g ∈ lipschitzGroup Q, g.val ∈ even Q ∧
      ∀ j ∈ S, (g*u).val * ι Q (E.b j) = ι Q (E.b j) * (g*u).val := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,one_mem _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,he,eq⟩ := ih (fun h => hr (Finset.mem_insert_of_mem h))
    obtain ⟨z,hz,ze,e⟩ := fourStep E _ (normalProduct _ _ hg hu) s i hi hr eq
    exact ⟨z*g,mul_mem hz hg,mul_mem ze he,by rw [mul_assoc]; exact e⟩

end KugaSatakeCliffordLifting
