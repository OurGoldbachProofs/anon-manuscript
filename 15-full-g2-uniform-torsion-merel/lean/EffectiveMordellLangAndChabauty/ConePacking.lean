module

public import EffectiveMordellLangAndChabauty.MordellLangInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open MeasureTheory Metric

variable {r : ℕ} {I : Type*}

lemma rankBallVolume (x : RankSpace r) {ρ : ℝ} (hp : 0 < ρ) :
    volume.real (ball x ρ) = ρ ^ r * volume.real (ball (0 : RankSpace r) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [finrank_euclideanSpace, measureReal_def]

/-- Place disjoint open balls of radius ρ inside a single ball.
No division by the dimension is needed, even for the zero space. -/
theorem rankBallPacking (T : Finset I) (v : I → RankSpace r) {ρ : ℝ} (hp : 0 < ρ)
    {K : ℕ} (hk : 0 < K)
    (inside : ∀ i ∈ T, ‖v i‖ + ρ ≤ K * ρ)
    (apart : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (v i) (v j)) :
    T.card ≤ K ^ r := by
  let b := fun i => ball (v i) ρ
  have disj : (T : Set I).PairwiseDisjoint b := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have h₁ : dist (v i) z < ρ := by rw [dist_comm]; exact mem_ball.mp hzi
    have h₂ : dist z (v j) < ρ := mem_ball.mp hzj
    linarith only [h₁, h₂, dist_triangle (v i) z (v j), apart i hi j hj hij]
  have sub : (⋃ i ∈ T, b i) ⊆ ball (0 : RankSpace r) (K * ρ) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right, add_comm]
    exact inside i hi
  have m := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne), rankBallVolume _ (by positivity)] at m
  let V := volume.real (ball (0 : RankSpace r) 1)
  have hv : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have sum : (∑ i ∈ T, volume.real (b i)) = (T.card : ℝ) * (ρ ^ r * V) := by
    simp [b, rankBallVolume _ hp, V]
  rw [sum, mul_pow, mul_assoc] at m
  have bound : (T.card : ℝ) ≤ (K : ℝ) ^ r :=
    le_of_mul_le_mul_right m (mul_pos (pow_pos hp r) hv)
  exact_mod_cast bound

/-- Chordal version of the spherical-code estimate. -/
theorem sphericalCode (T : Finset I) (u : I → RankSpace r)
    (unit : ∀ i ∈ T, ‖u i‖ = 1)
    (apart : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 / 2 ≤ dist (u i) (u j)) :
    T.card ≤ 5 ^ r := by
  apply rankBallPacking T u (ρ := 1 / 4) (by norm_num) (by decide)
  · intro i hi
    rw [unit i hi]
    norm_num
  · intro i hi j hj hij
    norm_num
    exact apart i hi j hj hij

/-- Greedy selection with an upper bound for the number of points
discarded at a step. Indices and all their multiplicities are counted. -/
lemma selectSeparated (T : Finset I) (v : I → RankSpace r) {R : ℝ} (hr : 0 < R)
    {B : ℕ} (localBound : ∀ i : I, (T.filter fun j => dist (v i) (v j) < R).card ≤ B) :
    ∃ U ⊆ T, T.card ≤ B * U.card ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → R ≤ dist (v i) (v j) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨∅, Finset.empty_subset _, by simp [he], by simp⟩
    let F := T.filter fun j => ¬dist (v x) (v j) < R
    have fs : F ⊆ T := Finset.filter_subset _ _
    have xf : x ∉ F := by simp [F, hx, hr]
    obtain ⟨U, us, uc, sep⟩ := ih F ⟨fs, fun h => xf (h hx)⟩
      (fun i => (Finset.card_le_card (Finset.filter_subset_filter _ fs)).trans (localBound i))
    refine ⟨insert x U, Finset.insert_subset hx (us.trans fs), ?_, ?_⟩
    · have xu : x ∉ U := fun h => xf (us h)
      rw [Finset.card_insert_of_notMem xu, Nat.mul_succ]
      have part : (T.filter fun j => dist (v x) (v j) < R).card + F.card = T.card :=
        Finset.card_filter_add_card_filter_not _
      rw [← part, Nat.add_comm]
      exact Nat.add_le_add uc (localBound x)
    · have sep' : ∀ i ∈ U, R ≤ dist (v x) (v i) :=
        fun i hi => le_of_not_gt (Finset.mem_filter.mp (us hi)).2
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hiU
      · exact sep' j ((Finset.mem_insert.mp hj).resolve_left (Ne.symm hij))
      rcases Finset.mem_insert.mp hj with rfl | hjU
      · rw [dist_comm]
        exact sep' i hiU
      exact sep i hiU j hjU hij

variable {G : Type*} [AddCommGroup G] {v : G →+ RankSpace r}
  {a : ℚ} {frame : ℝ} {B : ℕ}

/-- Translation in the actual group is injective even when many
torsion translates have identical Euclidean coordinates. -/
lemma translatedSmallCount (small : UniformLangHeight (ntSquare v) a frame B)
    (T : Finset G) (P : G) :
    (T.filter fun Q => dist (v P) (v Q) < Real.sqrt ((a : ℝ) * frame)).card ≤ B := by
  classical
  let U := T.filter fun Q => dist (v P) (v Q) < Real.sqrt ((a : ℝ) * frame)
  have inject : Function.Injective (fun Q => P - Q) := fun _ _ h => sub_right_inj.mp h
  change U.card ≤ B
  rw [← Finset.card_image_of_injective U inject]
  apply small.count
  intro R hR
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
  have h := (Finset.mem_filter.mp hQ).2
  rw [ntSquare, map_sub, ← dist_eq_norm_sub]
  exact ((Real.lt_sqrt dist_nonneg).mp h).le

/-- Promote the fixed small-points estimate to an arbitrary threshold. -/
theorem enlargeSmallCount (small : UniformLangHeight (ntSquare v) a frame B)
    (T : Finset G) {m : ℕ}
    (bound : ∀ P ∈ T, ntSquare v P ≤ (m : ℝ) ^ 2 * ((a : ℝ) * frame)) :
    T.card ≤ B * (2 * m + 1) ^ r := by
  have h₀ : 0 < (a : ℝ) * frame :=
    mul_pos (by exact_mod_cast small.fraction) small.scale
  let R := Real.sqrt ((a : ℝ) * frame)
  have hr : 0 < R := Real.sqrt_pos.mpr h₀
  obtain ⟨U, sub, hc, sep⟩ := selectSeparated T v hr (translatedSmallCount small T)
  refine hc.trans (Nat.mul_le_mul_left B ?_)
  apply rankBallPacking U v (ρ := R / 2) (by positivity) (by omega)
  · intro i hi
    have h : ‖v i‖ ^ 2 ≤ ((m : ℝ) * R) ^ 2 := by
      rw [mul_pow, show R ^ 2 = (a : ℝ) * frame from Real.sq_sqrt h₀.le]
      exact bound i (sub hi)
    have h' := le_of_sq_le_sq h (by positivity)
    push_cast
    linarith only [h']
  · intro i hi j hj hij
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact sep i hi j hj hij


#print axioms rankBallVolume
#print axioms rankBallPacking
#print axioms sphericalCode
#print axioms selectSeparated
#print axioms translatedSmallCount
#print axioms enlargeSmallCount

end EffectiveMordellLangAndChabauty
