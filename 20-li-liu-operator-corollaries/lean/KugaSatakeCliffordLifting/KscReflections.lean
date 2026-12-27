import KugaSatakeCliffordLifting.KscOctAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
variable {n : ℕ} (D : Orthogonal Q n)

def vu (x : V) (h : Q x ≠ 0) : (CliffordAlgebra Q)ˣ :=
  (isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr h)).unit

theorem vectorIn (x : V) (h : Q x ≠ 0) : vu x h ∈ lipschitzGroup Q :=
  Subgroup.subset_closure ⟨x, rfl⟩

theorem signedProduct (S : Finset (Fin (n+1))) :
    ∃ g ∈ lipschitzGroup Q, ∀ i, g.val * ι Q (D.b i) =
      (if i ∈ S then -((-1:K)^S.card) else (-1:K)^S.card) • (ι Q (D.b i) * g.val) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨vu _ (D.regular j) * g,mul_mem (vectorIn _ _) hg,fun i => ?_⟩
    rw [Units.val_mul, mul_assoc, e, mul_smul_comm, Finset.card_insert_of_notMem hj,pow_succ]
    change _ • (ι Q (D.b j) * (ι Q (D.b i) * g.val)) =
      _ • (ι Q (D.b i) * (ι Q (D.b j) * g.val))
    by_cases a : i = j
    · subst i; simp [hj]
    rw [ι_mul_ι_mul_of_isOrtho _ (D.orth _ _ (Ne.symm a))]
    simp only [Finset.mem_insert, a, false_or, mul_neg_one]
    split <;> simp

theorem volumeUnit (E : Orthogonal Q 7) :
    ∃ g ∈ lipschitzGroup Q, ∀ i, g.val * ι Q (E.b i) = -(ι Q (E.b i) * g.val) := by
  obtain ⟨g,h,e⟩ := signedProduct E Finset.univ
  exact ⟨g,h,fun i => by simpa [show (-1:K)^8 = 1 by ring] using e i⟩

def normalizes (u : (CliffordAlgebra Q)ˣ) : Prop :=
  ∀ v, ∃ w, u.val * ι Q v = ι Q w * u.val

variable [CharZero K]

theorem normalProduct (g u : (CliffordAlgebra Q)ˣ) (hg : g ∈ lipschitzGroup Q)
    (hu : normalizes u) : normalizes (g*u) := by
  intro v
  obtain ⟨w,h⟩ := hu v
  obtain ⟨z,hz⟩ := lipschitzGroup.conjAct_smul_ι_mem_range_ι hg w
  rw [ConjAct.units_smul_def,ConjAct.ofConjAct_toConjAct] at hz
  refine ⟨z,?_⟩
  rw [Units.val_mul,mul_assoc,h,hz,mul_assoc _ (g⁻¹).val, ← mul_assoc (g⁻¹).val,
    Units.inv_mul,one_mul,mul_assoc]

theorem transportedSquare (u : (CliffordAlgebra Q)ˣ) {v w : V}
    (h : u.val * ι Q v = ι Q w * u.val) : Q w = Q v := by
  apply (algebraMap K (CliffordAlgebra Q)).injective
  apply u.isUnit.mul_right_cancel
  rw [← ι_sq_scalar, mul_assoc, ← h, ← mul_assoc, ← h, mul_assoc, ι_sq_scalar, Algebra.commutes]

theorem transportedPerp (u : (CliffordAlgebra Q)ˣ) {v w z : V}
    (h : u.val * ι Q v = ι Q w * u.val) (hz : u.val * ι Q z = ι Q z * u.val)
    (hv : Q.IsOrtho v z) : Q.IsOrtho w z := by
  have he : u.val * ι Q (v+z) = ι Q (w+z) * u.val := by rw [map_add,map_add,mul_add,add_mul,h,hz]
  rw [QuadraticMap.isOrtho_def, transportedSquare u he, transportedSquare u h]
  exact hv

theorem alignStep (E : Orthogonal Q 7) (u : (CliffordAlgebra Q)ˣ) (hu : normalizes u)
    (S : Finset (Fin 8)) (i : Fin 8) (hi : i ∉ S)
    (hs : ∀ j ∈ S, u.val * ι Q (E.b j) = ι Q (E.b j) * u.val) :
    ∃ g ∈ lipschitzGroup Q, ∀ j ∈ insert i S, (g*u).val * ι Q (E.b j) =
      ι Q (E.b j) * (g*u).val := by
  obtain ⟨w,hw⟩ := hu (E.b i)
  have he := transportedSquare u hw
  have hm (j) (hj : j ∈ S) : Q.IsOrtho (E.b i) (E.b j) :=
    E.orth _ _ (by rintro rfl; contradiction)
  have hp (j) (hj : j ∈ S) := transportedPerp u hw (hs j hj) (hm j hj)
  have eq : ι Q w * ι Q w = ι Q (E.b i) * ι Q (E.b i) := by rw [ι_sq_scalar,ι_sq_scalar,he]
  have finish (g : (CliffordAlgebra Q)ˣ) (hg : g ∈ lipschitzGroup Q)
      (eg : g.val * ι Q w = ι Q (E.b i) * g.val)
      (cg : ∀ j ∈ S, g.val * ι Q (E.b j) = ι Q (E.b j) * g.val) :
      ∃ g ∈ lipschitzGroup Q, ∀ j ∈ insert i S, (g*u).val * ι Q (E.b j) =
        ι Q (E.b j) * (g*u).val := by
    refine ⟨g,hg,fun j hj => ?_⟩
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
    obtain ⟨z,hz,ez⟩ := volumeUnit E
    refine finish (z * vu _ hn) (mul_mem hz (vectorIn _ hn)) ?_ ?_
    · have e : ι Q (w-E.b i) * ι Q w = -(ι Q (E.b i) * ι Q (w-E.b i)) := by
        rw [map_sub,sub_mul,mul_sub,eq,neg_sub]
      change z.val * ι Q (w-E.b i) * ι Q w = ι Q (E.b i) * (z.val * ι Q (w-E.b i))
      rw [mul_assoc,e,mul_neg,← mul_assoc,ez,neg_mul,neg_neg,mul_assoc]
    · intro j hj
      apply Commute.eq
      refine antiCommute (ez j) (show ι Q (w-E.b i) * ι Q (E.b j) = -(ι Q (E.b j) * ι Q (w-E.b i)) from ?_)
      rw [map_sub,sub_mul,mul_sub,ι_mul_ι_comm_of_isOrtho (hp j hj),
        ι_mul_ι_comm_of_isOrtho (hm j hj),neg_sub_neg,neg_sub]
  · refine finish (vu (E.b i) (E.regular i) * vu _ h)
      (mul_mem (vectorIn _ _) (vectorIn _ _)) ?_ ?_
    · change ι Q (E.b i) * ι Q (w+E.b i) * ι Q w = ι Q (E.b i) * (ι Q (E.b i) * ι Q (w+E.b i))
      rw [mul_assoc,map_add,add_mul,eq,add_comm (ι Q (E.b i) * ι Q (E.b i)),mul_add (ι Q (E.b i)) (ι Q w)]
    · intro j hj
      refine (antiCommute (ι_mul_ι_comm_of_isOrtho (hm j hj))
        (show ι Q (w+E.b i) * ι Q (E.b j) = -(ι Q (E.b j) * ι Q (w+E.b i)) from ?_)).eq
      rw [map_add,add_mul,mul_add,ι_mul_ι_comm_of_isOrtho (hp j hj),
        ι_mul_ι_comm_of_isOrtho (hm j hj),neg_add]

end KugaSatakeCliffordLifting
