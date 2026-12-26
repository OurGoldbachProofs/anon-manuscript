import AlgebraicLifting.EffectiveNS.Homogeneous

/-! Effective division when the highest homogeneous forms have no
common projective zero. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS

open MvPolynomial Macaulay Finset

variable {n t : ℕ} {K : Type} [Field K] {d : Fin n → ℕ} {f : Fin n → Form n K}

theorem le_critical (d : Fin n → ℕ) (i : Fin n) : d i ≤ critical d := by
  have hi : d i - 1 ≤ ∑ j, (d j - 1) :=
    single_le_sum (f := fun j => d j - 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  delta critical
  omega

theorem lower_degree {p : Form n K} (hp : p.totalDegree ≤ t+1)
    (hz : homogeneousComponent (t+1) p = 0) : p.totalDegree ≤ t := by
  apply Finset.sup_le
  intro s hs
  have he : s.degree ≠ t+1 := by
    intro he
    have hc := coeff_homogeneousComponent (t+1) p s
    rw [hz, ite_eq_left he] at hc
    exact mem_support_iff.mp hs hc.symm
  have h : s.degree ≤ t+1 := (le_totalDegree hs).trans hp
  change s.degree ≤ t
  omega

theorem cancel_top (hf : ∀ i, (f i).totalDegree ≤ d i)
    {p : Form n K} (hp : p.totalDegree ≤ t+1) (ht : critical d ≤ t+1)
    {g : Fin n → Form n K} (hg : ∀ i, (g i).IsHomogeneous (t+1 - d i))
    (he : ∑ i, g i * homogeneousComponent (d i) (f i) = homogeneousComponent (t+1) p) :
    (p - ∑ i, g i * f i).totalDegree ≤ t := by
  have hle (i) : d i ≤ t+1 := (le_critical d i).trans ht
  apply lower_degree
  · apply (totalDegree_sub _ _).trans
    apply max_le hp
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hg i).totalDegree_le (hf i)).trans
      (Nat.sub_add_cancel (hle i)).le)
  rw [map_sub, map_sum, sub_eq_zero, ← he]
  apply sum_congr rfl
  intro i _
  have e := clip_mul (hg i) (t+1) 0 (f i)
  rw [zero_add,clip,ite_eq_left (Nat.zero_le _),tsub_zero,
    clip,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self (hle i)] at e
  exact e.symm

variable [NeZero n] [IsAlgClosed K]

/-- A degree-filtered reduction to representatives of degree less than
the critical bound. No uniqueness of the representatives is needed. -/
theorem affine_division (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hz : ∀ x : Fin n → K, x ≠ 0 → ∃ i, eval x (homogeneousComponent (d i) (f i)) ≠ 0)
    (p : Form n K) (hp : p.totalDegree ≤ t) :
    ∃ (g : Fin n → Form n K) (r : Form n K),
      (∀ i, (g i).totalDegree ≤ t - d i) ∧ (∀ i, t < d i → g i = 0) ∧
      r.totalDegree < critical d ∧ ∑ i, g i * f i + r = p := by
  induction t generalizing p with
  | zero =>
    refine ⟨0,p,by simp,by simp,?_,by simp⟩
    exact lt_of_le_of_lt hp (by delta critical; omega)
  | succ t ih =>
    by_cases ht : critical d ≤ t+1
    · obtain ⟨u,hu,he⟩ := homogeneous hd (fun i => homogeneousComponent_isHomogeneous _ (f i))
        hz (homogeneousComponent_isHomogeneous _ p) ht
      obtain ⟨v,r,hv,_,hr,he'⟩ := ih _ (cancel_top hf hp ht hu he)
      refine ⟨fun i => u i + v i,r,?_,?_,hr,?_⟩
      · intro i
        exact (totalDegree_add _ _).trans (max_le (hu i).totalDegree_le
          ((hv i).trans (Nat.sub_le_sub_right (Nat.le_succ t) _)))
      · intro i hi
        exact (not_lt.mpr ((le_critical d i).trans ht) hi).elim
      · simp only [add_mul, sum_add_distrib, add_assoc, he', add_sub_cancel]
    exact ⟨0,p,by simp,by simp,lt_of_le_of_lt hp (not_le.mp ht),by simp⟩

end AlgebraicLifting.EffectiveNS
