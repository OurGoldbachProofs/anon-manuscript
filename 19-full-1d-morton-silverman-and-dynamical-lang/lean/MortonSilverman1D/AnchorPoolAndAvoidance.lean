import MortonSilverman1D.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Finset MvPolynomial
open scoped Classical

section Grid
variable {K U : Type*} [CommRing K] [Fintype U]
  {m g : ℕ} {G : MvPolynomial (Fin m) K} {ι : U → K}

private theorem grid_constant {P : MvPolynomial (Fin 0) K} (hP : P ≠ 0) :
    (univ.filter fun x : Fin 0 → U => eval (ι ∘ x) P = 0) = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro x _ hx
  rw [eq_C_of_isEmpty P, eval_C] at hx
  exact hP (by rw [eq_C_of_isEmpty P, hx, map_zero])

variable [IsDomain K]

/-- Fixing the tail leaves at most the univariate degree many roots, except
when the leading coefficient vanishes. In that case charge the entire fiber. -/
private theorem grid_fiber (hi : Function.Injective ι)
    (P : MvPolynomial (Fin (m+1)) K) (x : Fin m → U) :
    let p := finSuccEquiv K m P
    (univ.filter fun a : U => eval (ι ∘ Fin.cons a x) P = 0).card ≤
      p.natDegree + (if eval (ι ∘ x) p.leadingCoeff = 0 then 1 else 0) * Fintype.card U := by
  intro p
  split
  · exact (card_filter_le _ _).trans (by rw [card_univ, one_mul]; omega)
  next h =>
    rw [zero_mul, add_zero]
    let q := p.map (eval (ι ∘ x))
    have hq : q ≠ 0 := by
      intro he
      have hz : q.coeff p.natDegree = 0 := by rw [he, Polynomial.coeff_zero]
      rw [show q = p.map (eval (ι ∘ x)) from rfl, Polynomial.coeff_map,
        Polynomial.coeff_natDegree] at hz
      exact h hz
    have hroots : q.roots.card ≤ q.natDegree := by
      exact_mod_cast (Polynomial.card_roots hq).trans Polynomial.degree_le_natDegree
    refine (card_le_card_of_injOn (t := q.roots.toFinset) ι ?_ hi.injOn).trans
      (q.roots.toFinset_card_le.trans (hroots.trans Polynomial.natDegree_map_le))
    intro a ha
    have he := (mem_filter.mp ha).2
    have heq : ι ∘ (Fin.cons a x : Fin (m+1) → U) = Fin.cons (ι a) (ι ∘ x) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [heq, eval_eq_eval_mv_eval'] at he
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr he)

/-- Multiplication by the grid width avoids division and handles dimension zero. -/
private theorem grid_scaled (hi : Function.Injective ι) (hG : G ≠ 0) :
    (univ.filter fun x : Fin m → U => eval (ι ∘ x) G = 0).card * Fintype.card U ≤
      G.totalDegree * Fintype.card U ^ m := by
  induction m with
  | zero => rw [grid_constant hG]; simp
  | succ m ih =>
    let p := finSuccEquiv K m G
    have hp : p.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (finSuccEquiv K m).injective).mpr hG)
    have hdeg : p.leadingCoeff.totalDegree + p.natDegree ≤ G.totalDegree := by
      rw [← Polynomial.coeff_natDegree]
      exact totalDegree_coeff_finSuccEquiv_add_le G _ (by
        change p.coeff p.natDegree ≠ 0
        rwa [Polynomial.coeff_natDegree])
    let F := fun x : Fin (m+1) → U => if eval (ι ∘ x) G = 0 then 1 else (0 : ℕ)
    rw [card_filter, ← (Fin.consEquiv (fun _ : Fin (m+1) => U)).sum_comp F,
      Fintype.sum_prod_type_right]
    have hsum := sum_le_sum (s := univ) fun x _ => grid_fiber hi G x
    simp only [card_filter, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, ← sum_mul] at hsum
    specialize ih hp
    rw [card_filter] at ih
    refine (Nat.mul_le_mul_right (Fintype.card U) (hsum.trans (add_le_add_right ih _))).trans ?_
    · rw [pow_succ, ← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [mul_comm _ p.natDegree, ← add_mul, add_comm]
      exact Nat.mul_le_mul_right _ hdeg

theorem mvPolynomial_grid_zero_card_le (hi : Function.Injective ι) (hG : G ≠ 0)
    (hg : G.totalDegree ≤ g) :
    (univ.filter fun x : Fin m → U => eval (ι ∘ x) G = 0).card ≤
      g * Fintype.card U ^ (m-1) := by
  cases m with
  | zero => rw [grid_constant hG]; simp
  | succ m =>
    by_cases hu : Fintype.card U = 0
    · exact (card_filter_le _ _).trans (by simp [hu])
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hu)
    rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
    exact (grid_scaled hi hG).trans (Nat.mul_le_mul_right _ hg)

private theorem prod_degree {β : Type*} (s : Finset β) (F : β → MvPolynomial (Fin m) K)
    (hne : ∀ x ∈ s, F x ≠ 0) :
    (∏ x ∈ s, F x).totalDegree = ∑ x ∈ s, (F x).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s h ih =>
    rw [forall_mem_insert] at hne
    rw [prod_insert h, sum_insert h, totalDegree_mul_of_isDomain hne.1
      (prod_ne_zero_iff.mpr hne.2), ih hne.2]

private theorem difference_degree {i j : Fin m} (h : i ≠ j) :
    (X i - X j : MvPolynomial (Fin m) K).totalDegree = 1 := by
  refine le_antisymm ((totalDegree_sub _ _).trans (by simp)) ?_
  by_contra! he
  have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by omega :
    (X i - X j : MvPolynomial (Fin m) K).totalDegree ≤ 0))
  have h₀ := congrArg (eval (fun _ => (0 : K))) heq
  have h₁ := congrArg (eval (fun k => if i = k then (1 : K) else 0)) heq
  simp only [map_sub, eval_X, eval_C, h, ↓reduceIte, sub_zero] at h₀ h₁
  exact zero_ne_one (h₀.trans h₁.symm)

noncomputable def gridVandermonde (m : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin m) K := ∏ j, ∏ i ∈ Iio j, (X i - X j)

theorem gridVandermonde_spec (m : ℕ) (K : Type*) [CommRing K] [IsDomain K] :
    gridVandermonde m K ≠ 0 ∧ (gridVandermonde m K).totalDegree = m.choose 2 := by
  have hn : ∀ j : Fin m, ∀ i ∈ Iio j, (X i - X j : MvPolynomial (Fin m) K) ≠ 0 :=
    fun _ _ h => sub_ne_zero.mpr (X_injective.ne (mem_Iio.mp h).ne)
  have hp := fun j (_ : j ∈ (univ : Finset (Fin m))) => prod_ne_zero_iff.mpr (hn j)
  unfold gridVandermonde
  refine ⟨prod_ne_zero_iff.mpr hp, ?_⟩
  rw [prod_degree _ _ hp]
  trans ∑ j : Fin m, j.val
  · refine sum_congr rfl fun j _ => ?_
    rw [prod_degree _ _ (hn j)]
    trans ∑ _i ∈ Iio j, 1
    · exact sum_congr rfl fun _ h => difference_degree (mem_Iio.mp h).ne
    simp
  · rw [Fin.sum_univ_eq_sum_range (fun i => i), Nat.choose_two_right,
      ← sum_range_id_mul_two, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem vandermonde_avoidance_card_ge (hi : Function.Injective ι) (hG : G ≠ 0)
    (hg : G.totalDegree ≤ g) (hu : 2 * (g + m.choose 2) + 1 ≤ Fintype.card U) :
    (1 / 2 : ℝ) * (Fintype.card U : ℝ)^m ≤
      (Fintype.card {x : Fin m → U // Function.Injective x ∧ eval (ι ∘ x) G ≠ 0} : ℝ) := by
  let V := gridVandermonde m K
  obtain ⟨hv, hdeg⟩ := gridVandermonde_spec m K
  have hz := grid_scaled hi (mul_ne_zero hG hv)
  rw [totalDegree_mul_of_isDomain hG hv, hdeg] at hz
  let P := fun x : Fin m → U => eval (ι ∘ x) (G * V) = 0
  have hhalf : 2 * (univ.filter P).card ≤ Fintype.card U ^ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card U by omega)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left 2 hz).trans ?_
    rw [← mul_assoc, mul_comm (Fintype.card U ^ m)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hgood : (univ.filter (fun x => ¬ P x)) ⊆
      (univ.filter fun x : Fin m → U => Function.Injective x ∧ eval (ι ∘ x) G ≠ 0) := by
    intro x hx
    have h := (mem_filter.mp hx).2
    change eval (ι ∘ x) (G * gridVandermonde m K) ≠ 0 at h
    simp only [gridVandermonde, map_mul, mul_ne_zero_iff, map_prod, prod_ne_zero_iff,
      map_sub, eval_X, Function.comp_apply, sub_ne_zero] at h
    refine mem_filter.mpr ⟨mem_univ _, ?_, h.1⟩
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (h.2 j (mem_univ _) i (mem_Iio.mpr hlt) (congrArg ι hij)).elim
    · exact he
    · exact (h.2 i (mem_univ _) j (mem_Iio.mpr hgt) (congrArg ι hij.symm)).elim
  have hc := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hc
  rw [Fintype.card_subtype]
  have hnat : Fintype.card U ^ m ≤ 2 * (univ.filter
      fun x : Fin m → U => Function.Injective x ∧ eval (ι ∘ x) G ≠ 0).card := by
    have := card_le_card hgood
    omega
  rw [one_div, inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast hnat
end Grid

noncomputable def poolLambda (d : ℕ) : ℝ := 1 / (2 * (2 * (d : ℝ) + 1) * (d + 1))
noncomputable def poolRho (d : ℕ) : ℝ := 1 / (4 * ((d : ℝ) + 1))
noncomputable def poolThreshold (d : ℕ) : ℝ :=
  2 * (1 + Real.log (Nat.factorial (2*d+1)))

section Pool
variable {α : Type} {d : ℕ} {H : ℝ} {f : α → α} {h : α → ℝ} {S : Finset α}

private theorem few_low_edges (hminor : MinorHeightInterpolationInput d H f h)
    (hH : poolThreshold d < H) :
    (S.filter fun x => h x < poolLambda d * H ∧ h (f x) < poolLambda d * H).card ≤ 2*d := by
  by_contra! hbad
  obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hbad)
  have hbound : (∑ x ∈ U, ((d : ℝ) * h x + h (f x))) ≤ H / 2 := by
    calc
      _ ≤ ∑ _x ∈ U, (((d : ℝ) + 1) * (poolLambda d * H)) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hin, hout⟩ := (mem_filter.mp (hU hx)).2
        rw [add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hin.le (by positivity)) hout.le
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, hcard]
        push_cast
        unfold poolLambda
        field_simp
  unfold poolThreshold at hH
  linarith only [hbound, hH, hminor U hcard]

variable [DecidableEq α]

/-- Charge each edge to a high endpoint, allowing at most one outgoing edge
and at most d incoming edges per point. -/
theorem lemma5_high_point_pool (hminor : MinorHeightInterpolationInput d H f h)
    (hH : poolThreshold d < H) (hl : 4*d ≤ S.card)
    (hf : ∀ y, (S.filter fun x => f x = y).card ≤ d) :
    poolRho d * ((S ∪ S.image f).card : ℝ) ≤
      (((S ∪ S.image f).filter fun x => poolLambda d * H ≤ h x).card : ℝ) := by
  let T := S ∪ S.image f
  let pool := T.filter (fun x => poolLambda d * H ≤ h x)
  let low := S.filter fun x => h x < poolLambda d * H ∧ h (f x) < poolLambda d * H
  let incoming := S.filter fun x => f x ∈ pool
  have hlow : low.card ≤ 2*d := few_low_edges hminor hH
  have hinc : incoming.card ≤ d * pool.card := by
    refine card_le_mul_card_image_of_maps_to (f := f) (fun _ hx => (mem_filter.mp hx).2)
      d (fun y _ => ?_)
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hf y)
  have hcover : S ⊆ low ∪ (pool ∪ incoming) := by
    intro x hx
    by_cases hin : poolLambda d * H ≤ h x
    · exact mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨mem_union_left _ hx, hin⟩))
    by_cases hout : poolLambda d * H ≤ h (f x)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,
        mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem f hx), hout⟩⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hx, lt_of_not_ge hin, lt_of_not_ge hout⟩)
  have hcost := (card_le_card hcover).trans (card_union_le _ _)
  have hsplit := card_union_le pool incoming
  have hsize : T.card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hnat : T.card ≤ 4 * (d+1) * pool.card := by
    rw [mul_assoc, add_mul, one_mul]
    omega
  unfold poolRho
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast hnat

end Pool

theorem high_pool_subtype {α : Type} [DecidableEq α] {d : ℕ} {H : ℝ}
    {f : α → α} {h : α → ℝ} {S : Finset α}
    (hminor : MinorHeightInterpolationInput d H f h)
    (hH : poolThreshold d < H) (hl : 4*d ≤ S.card)
    (hf : ∀ y, (S.filter fun x => f x = y).card ≤ d) :
    let T := S ∪ S.image f
    poolRho d * (Fintype.card T : ℝ) ≤
      (Nat.card {x : T // poolLambda d * H ≤ h x.val} : ℝ) := by
  intro T
  rw [Fintype.card_coe, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change poolRho d * (T.card : ℝ) ≤
    ((T.attach.filter fun x => poolLambda d * H ≤ h x.val).card : ℝ)
  rw [filter_attach (fun x => poolLambda d * H ≤ h x), card_map, card_attach]
  exact lemma5_high_point_pool hminor hH hl hf

theorem rational_grid_eval {K : Type} [Field K] [CharZero K] {m : ℕ}
    (G : MvPolynomial (Fin m) ℚ) (hne : G ≠ 0) :
    ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧
      ∀ z : Fin m → K, eval z P ≠ 0 → aeval z G ≠ 0 := by
  refine ⟨MvPolynomial.map (algebraMap ℚ K) G,
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ K).injective)).mpr hne, ?_⟩
  intro z hz
  rw [eval_map] at hz
  exact hz
