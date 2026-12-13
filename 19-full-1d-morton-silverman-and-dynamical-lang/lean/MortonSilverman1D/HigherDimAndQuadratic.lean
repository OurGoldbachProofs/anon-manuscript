import MortonSilverman1D.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Finset

/-- One half the primitive count, by divisor inversion of the fixed point count. -/
def bmNu (n : ℕ) : ℕ :=
  2 ^ (n - 1) - ∑ j ∈ n.properDivisors.attach, bmNu j.val
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp j.property).2

private lemma nu_eq (n : ℕ) :
    bmNu n = 2 ^ (n - 1) - ∑ j ∈ n.properDivisors, bmNu j := by
  rw [bmNu, ← Finset.sum_attach n.properDivisors bmNu]

def bmCorrection (n : ℕ) : ℕ :=
  ∑ j ∈ n.properDivisors, j * bmNu j * Nat.totient (n / j)

noncomputable def bmSigma (n : ℕ) : ℝ :=
  ((n : ℝ) - 3) / 2 - bmCorrection n / (2 * (bmNu n : ℝ))

private lemma nu_mass (n : ℕ) :
    ∑ j ∈ n.properDivisors, bmNu j < 2 ^ (n / 2) := by
  have sub : n.properDivisors ⊆ Ico 1 (n / 2 + 1) := by
    intro j hj
    refine mem_Ico.mpr ⟨Nat.pos_of_mem_properDivisors hj, ?_⟩
    obtain ⟨h, hjn⟩ := Nat.mem_properDivisors.mp hj
    have hj' := Nat.le_of_dvd (Nat.sub_pos_of_lt hjn) (Nat.dvd_sub h (dvd_refl j))
    omega
  calc
    _ ≤ ∑ j ∈ Ico 1 (n / 2 + 1), bmNu j := sum_le_sum_of_subset sub
    _ ≤ ∑ j ∈ Ico 1 (n / 2 + 1), 2 ^ (j - 1) := by
      apply sum_le_sum
      intro j _
      rw [nu_eq]
      exact Nat.sub_le _ _
    _ < _ := by
      rw [sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      rw [Nat.geomSum_eq (by decide : 2 ≤ 2)]
      simp

/-- Identify the recurrence with the Möbius sum of §8.2, including the factor two. -/
theorem bmNu_moebius (n : ℕ) (hn : 0 < n) :
    2 * (bmNu n : ℤ) =
      ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n / j) * (2 : ℤ) ^ j := by
  have fixed : ∀ k > 0, ∑ j ∈ Nat.divisors k, 2 * (bmNu j : ℤ) = 2 ^ k := by
    intro k hk
    have hmass := (nu_mass k).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : k / 2 ≤ k - 1))
    have eq : ∑ j ∈ k.divisors, bmNu j = 2 ^ (k - 1) := by
      rw [← Nat.insert_self_properDivisors hk.ne', sum_insert Nat.self_notMem_properDivisors,
        nu_eq, Nat.sub_add_cancel hmass]
    rw [← mul_sum, ← Nat.cast_sum, eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ',
      Nat.sub_add_cancel hk]
  have inv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp fixed n hn
  simp only [Int.cast_id] at inv
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (ArithmeticFunction.moebius i : ℤ) * 2 ^ j)]
    at inv
  exact inv.symm


theorem bm_exponential_growth (n : ℕ) (hn : 9 ≤ n) :
    (n : ℝ) + 1 < (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
  suffices h : (n : ℝ) + 1 < (2 : ℝ) ^ ((n : ℝ) / 2) / 2 by
    rwa [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
  have sq : (2 * ((n : ℝ) + 1)) ^ 2 < (2 : ℝ) ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k h ih =>
      have hk : (9 : ℝ) ≤ k := by exact_mod_cast h
      rw [pow_succ (2 : ℝ) k, Nat.cast_succ]
      nlinarith only [hk, ih, sq_nonneg (k : ℝ)]
  rw [Real.rpow_div_two_eq_sqrt _ (by norm_num), Real.rpow_natCast, lt_div_iff₀ (by norm_num)]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : ((Real.sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n := by rw [pow_right_comm, hs]
  nlinarith only [sq, he, show 0 ≤ (Real.sqrt 2) ^ n by positivity]

theorem bm_large_estimates (n : ℕ) (hn : 9 ≤ n) :
    2 ^ (n - 1) - 2 ^ (n / 2) ≤ bmNu n ∧ bmCorrection n < bmNu n := by
  have growth : (n + 1) * 2 ^ (n / 2) < 2 ^ (n - 1) := by
    have hhalf : ((↑(n / 2 : ℕ)) : ℝ) ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show n / 2 * 2 ≤ n by omega)
    have he : ((n : ℝ) + 1) * 2 ^ (n / 2) < (2 : ℝ) ^ (n - 1) := by
      calc
        _ < (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (bm_exponential_growth n hn)
          · rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
          · positivity
          · positivity
        _ = _ := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          congr 1
          ring
    exact_mod_cast he
  have hc : bmCorrection n ≤ n * ∑ j ∈ n.properDivisors, bmNu j := by
    rw [bmCorrection, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_right_comm]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left j (Nat.totient_le _)).trans_eq
      (Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hj).1)
  rw [add_mul, one_mul] at growth
  have hmass := nu_mass n
  have := Nat.mul_le_mul_left n hmass.le
  rw [nu_eq]
  omega

theorem bmNu_lower_real (n : ℕ) (hn : 9 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) - 1) - 2 ^ ((n : ℝ) / 2) ≤ bmNu n := by
  have hs : 2 ^ (n - 1) ≤ bmNu n + 2 ^ (n / 2) :=
    Nat.sub_le_iff_le_add.mp (bm_large_estimates n hn).1
  have hhalf : ((↑(n / 2 : ℕ)) : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show n / 2 * 2 ≤ n by omega)
  rw [sub_le_iff_le_add, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ n),
    Real.rpow_natCast]
  calc
    _ ≤ (bmNu n : ℝ) + 2 ^ (n / 2) := by exact_mod_cast hs
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact add_le_add_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf) _

def bmGenus (n : ℕ) : ℕ :=
  (2 + (n - 3) * bmNu n - bmCorrection n) / 2

theorem bm_small_table :
    [3,4,5,6,7,8].map bmNu = [3,6,15,27,63,120] ∧
    [3,4,5,6,7,8].map bmGenus = [0,2,14,34,124,285] := by
  decide +kernel

theorem bousch_morton_sigma_gt_half_sub_two (n : ℕ) (hn : 3 ≤ n) :
    ((n : ℝ) - 4) / 2 < bmSigma n := by
  have hc : bmCorrection n < bmNu n := by
    by_cases h9 : 9 ≤ n
    · exact (bm_large_estimates n h9).2
    interval_cases n <;> decide +kernel
  have h : (bmCorrection n : ℝ) < bmNu n := by exact_mod_cast hc
  have hpos : 0 < (bmNu n : ℝ) := lt_of_le_of_lt (by positivity) h
  have hr : (bmCorrection n : ℝ) / (2 * bmNu n) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold bmSigma
  linarith

def QuadraticRange (D m n : ℕ) : Prop :=
  2 * D + 2 ≤ n ∨ 2 * D + 3 + (if n = 2 then 1 else 0) ≤ m + n

theorem quadratic_range_implies_sigma_gt {D m n : ℕ} {σ : ℝ} (hD : 1 ≤ D)
    (hn : 1 ≤ n) (hr : QuadraticRange D m n)
    (hs : bmSigma n + 1/2 * max 0 ((m : ℝ) - 1) ≤ σ) : (D : ℝ) - 1 < σ := by
  have ha := le_max_left (0 : ℝ) ((m : ℝ) - 1)
  have hb := le_max_right (0 : ℝ) ((m : ℝ) - 1)
  unfold QuadraticRange at hr
  by_cases h : 3 ≤ n
  · have hc := bousch_morton_sigma_gt_half_sub_two n h
    rcases hr with h1 | h2
    · have h1' : 2 * (D : ℝ) + 2 ≤ n := by exact_mod_cast h1
      linarith
    · have h2' : 2 * (D : ℝ) + 3 ≤ (m : ℝ) + n := by
        exact_mod_cast (show 2 * D + 3 ≤ m + n by omega)
      linarith
  have hm : 2 * (D : ℝ) + 2 ≤ m := by exact_mod_cast (show 2 * D + 2 ≤ m by split at hr <;> omega)
  have he : bmSigma n = -1 := by
    have h1 : bmCorrection 1 = 0 ∧ bmNu 1 = 1 := by decide +kernel
    have h2 : bmCorrection 2 = 1 ∧ bmNu 2 = 1 := by decide +kernel
    interval_cases n <;> norm_num [bmSigma, h1, h2]
  linarith

theorem theorem11_quadratic_effective_finiteness {α : Type} {D B : ℕ}
    {portrait : ℕ → ℕ → Set α} {disc hc : α → ℝ} {slope : ℕ → ℕ → ℝ}
    (hD : 1 ≤ D) (arith : QuadraticHalfHeightAndDynatomicInput D portrait disc hc bmSigma slope)
    (bound : ∀ m n, 1 ≤ n → (portrait m n).Nonempty → m + n ≤ B) :
    {x | ∃ m n, 1 ≤ n ∧ QuadraticRange D m n ∧ x ∈ portrait m n}.Finite := by
  obtain ⟨C, _, h⟩ := arith
  let indices := {p : ℕ × ℕ | p.1 + p.2 ≤ B ∧ 1 ≤ p.2 ∧ QuadraticRange D p.1 p.2}
  have hfin : indices.Finite := by
    apply ((Set.finite_Iic B).prod (Set.finite_Iic B)).subset
    rintro ⟨m,n⟩ ⟨hle, _⟩
    exact ⟨show m ≤ B by omega, show n ≤ B by omega⟩
  have hall : (⋃ p ∈ indices, portrait p.1 p.2).Finite := by
    apply hfin.biUnion
    rintro ⟨m,n⟩ ⟨_, hn, hr⟩
    obtain ⟨hd, hs, hf⟩ := h m n hn
    exact hf hd (quadratic_range_implies_sigma_gt hD hn hr hs)
  apply hall.subset
  rintro x ⟨m,n,hn,hr,hx⟩
  exact Set.mem_iUnion₂.mpr ⟨(m,n), ⟨bound m n hn ⟨x,hx⟩, hn, hr⟩, hx⟩

/-- Level zero is the projective line. -/
def towerBound (B : ℕ → ℕ → ℕ) (d D : ℕ) : ℕ → ℕ
  | 0 => B d D
  | k + 1 =>
    let M := towerBound B d D k
    1 + M * d ^ M * ((Icc 1 M).sup fun j => B (d ^ j) D)

/-- Projection away from the center. Each fiber maps by its tail map into
    the line over a periodic point, where the return map has degree d^j. -/
def ProjectionStep {α : Type} [DecidableEq α] (B : ℕ → ℕ → ℕ) (d D : ℕ)
    (base total : Finset α) : Prop :=
  ∃ (center : α) (π : α → α),
    (∀ x ∈ total.erase center, π x ∈ base) ∧
    ∀ y ∈ base, ∃ (i j : ℕ) (tail : α → α) (line : Finset α),
      i ≤ base.card ∧ 1 ≤ j ∧ j ≤ base.card ∧ line.card ≤ B (d ^ j) D ∧
      let fiber := (total.erase center).filter fun x => π x = y
      (∀ x ∈ fiber, tail x ∈ line) ∧
      ∀ z ∈ line, (fiber.filter fun x => tail x = z).card ≤ d ^ i

theorem theorem8_projection_tower_bound {α : Type} [DecidableEq α]
    {B : ℕ → ℕ → ℕ} {d D N : ℕ} (T : ℕ → Finset α) (hd : 2 ≤ d)
    (first : (T 0).card ≤ B d D)
    (step : ∀ k < N, ProjectionStep B d D (T k) (T (k+1))) :
    (T N).card ≤ towerBound B d D N := by
  induction N with
  | zero => exact first
  | succ n ih =>
    let M := towerBound B d D n
    let R := (Icc 1 M).sup fun j => B (d ^ j) D
    have hM : (T n).card ≤ M := ih fun k hk => step k (by omega)
    obtain ⟨c, π, hπ, hlines⟩ := step n (by omega)
    have h := card_le_mul_card_image_of_maps_to hπ (d ^ M * R) (by
      intro y hy
      obtain ⟨i,j,t,U,hi,hj,hj',hu,ht,hf⟩ := hlines y hy
      have hR : B (d ^ j) D ≤ R := le_sup (f := fun j => B (d ^ j) D)
        (mem_Icc.mpr ⟨hj, hj'.trans hM⟩)
      exact (card_le_mul_card_image_of_maps_to ht (d ^ i) hf).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (hi.trans hM)) (hu.trans hR)))
    change (T (n+1)).card ≤ 1 + M * d ^ M * R
    rw [mul_assoc, mul_comm M]
    have h' := h.trans (Nat.mul_le_mul_left _ hM)
    by_cases hc : c ∈ T (n+1)
    · rw [card_erase_of_mem hc] at h'
      omega
    · rw [erase_eq_of_notMem hc] at h'
      omega

def tailBound (d M : ℕ) : ℕ :=
  ∑ v ∈ range (M+1), ∑ u ∈ range v, (d ^ u + d ^ v)

private theorem finite_orbit_repeat {β : Type} {M : ℕ} {g : β → β} {z : β}
    (orbit : ∃ U : Finset β, U.card ≤ M ∧ ∀ j : ℕ, g^[j] z ∈ U) :
    ∃ v ∈ range (M+1), ∃ u ∈ range v, g^[u] z = g^[v] z := by
  obtain ⟨U, hu, hg⟩ := orbit
  obtain ⟨r, hr, s, hs, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (M+1)) (t := U) (f := fun j => g^[j] z)
    (by rw [card_range]; omega) (fun j _ => hg j)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨s,hs,r,mem_range.mpr h,he⟩
  · exact ⟨r,hr,s,mem_range.mpr h,he.symm⟩

private theorem product_lift_bound {α β : Type} {s : ℕ}
    {T : Finset α} {lift : α → Fin s → β} (hinj : Set.InjOn lift ↑T)
    (C : Fin s → ℕ) (cover : ∀ i, ∃ U : Finset β, U.card ≤ C i ∧ ∀ x ∈ T, lift x i ∈ U) :
    T.card ≤ ∏ i, C i := by
  choose U hU hx using cover
  calc
    _ ≤ (Fintype.piFinset U).card := card_le_card_of_injOn lift
      (fun x h => Fintype.mem_piFinset.mpr fun i => hx i x h) hinj
    _ ≤ _ := by
      rw [Fintype.card_piFinset]
      exact prod_le_prod fun i _ => hU i

theorem corollary9_finite_factor_bound {α β : Type} [DecidableEq β]
    {s a b D : ℕ} {B : ℕ → ℕ → ℕ} (T : Finset α) (lift : α → Fin s → β)
    (d : Fin s → ℕ) (g : Fin s → β → β) (hinj : Set.InjOn lift ↑T)
    (orbit : ∀ x ∈ T, ∀ i, ∃ U : Finset β, U.card ≤ B (d i) (a*b*D) ∧
      ∀ j : ℕ, (g i)^[j] (lift x i) ∈ U)
    (roots : ∀ (i : Fin s) (u v : ℕ), u < v → ∃ U : Finset β,
      U.card ≤ d i ^ u + d i ^ v ∧ ∀ z, (g i)^[u] z = (g i)^[v] z → z ∈ U) :
    ((∀ i, ∃ U : Finset β, U.card ≤ B (d i) (a*b*D) ∧ ∀ x ∈ T, lift x i ∈ U) →
      T.card ≤ ∏ i, B (d i) (a*b*D)) ∧
    T.card ≤ ∏ i, tailBound (d i) (B (d i) (a*b*D)) := by
  refine ⟨product_lift_bound hinj _, product_lift_bound hinj _ ?_⟩
  intro i
  choose! U hU hz using roots i
  let M := B (d i) (a*b*D)
  refine ⟨(range (M+1)).biUnion (fun v => (range v).biUnion fun u => U u v), ?_, ?_⟩
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro v _
    apply card_biUnion_le.trans
    exact sum_le_sum fun u hu => hU u v (mem_range.mp hu)
  · intro x hx
    obtain ⟨v,hv,u,hu,h⟩ := finite_orbit_repeat (orbit x hx i)
    exact mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr ⟨u,hu,hz u v (mem_range.mp hu) _ h⟩⟩


/-! Orbit consequences for a map with an exactly scaling height. -/
section Orbits

variable {α : Type} {f : α → α} {h : α → ℝ} {d B : ℕ} {a H : ℝ}

private lemma scaling_iterate (scale : ∀ x, h (f x) = d * h x) (x : α) (j : ℕ) :
    h (f^[j] x) = (d : ℝ)^j * h x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', scale, ih, pow_succ', mul_assoc]

theorem preper_from_small (hd : 2 ≤ d) (ha : 0 < a) (hH : 1 ≤ H)
    (scale : ∀ x, h (f x) = d * h x)
    (small : ∀ S : Finset α, (∀ x ∈ S, h x ≤ a * H) → S.card ≤ B) :
    ∃ U : Finset α, U.card ≤ B ∧ ∀ x, (¬Function.Injective fun j : ℕ => f^[j] x) → x ∈ U := by
  let P := {x : α | ¬Function.Injective fun j : ℕ => f^[j] x}
  have bound : ∀ S : Finset α, ↑S ⊆ P → S.card ≤ B := by
    intro S hS
    apply small
    intro x hx
    obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp (hS hx)
    have he' : h (f^[i] x) = h (f^[j] x) := congrArg h he
    rw [scaling_iterate scale, scaling_iterate scale] at he'
    have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have hz : h x = 0 := by
      by_contra hn
      exact hne ((pow_right_strictMono₀ hd').injective (mul_right_cancel₀ hn he'))
    rw [hz]
    positivity
  have hfin : P.Finite := by
    by_contra hInf
    obtain ⟨S, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hInf (B+1)
    have := bound S hs
    omega
  exact ⟨hfin.toFinset, bound _ (fun _ hx => hfin.mem_toFinset.mp hx),
    fun _ hx => hfin.mem_toFinset.mpr hx⟩

theorem gap_from_small (hd : 2 ≤ d) (ha : 0 < a) (hH : 1 ≤ H)
    (scale : ∀ x, h (f x) = d * h x)
    (small : ∀ S : Finset α, (∀ x ∈ S, h x ≤ a * H) → S.card ≤ B)
    (x : α) (wandering : Function.Injective fun j : ℕ => f^[j] x) :
    a / (d : ℝ)^B * H < h x := by
  classical
  by_contra! hx
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hpos : 0 < (d : ℝ) ^ B := by positivity
  have hcard := small ((range (B+1)).image fun j => f^[j] x) (by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [scaling_iterate scale]
    calc
      _ ≤ (d : ℝ)^j * (a / (d : ℝ)^B * H) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ (d : ℝ)^B * (a / (d : ℝ)^B * H) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hd'.le (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne'])
  rw [card_image_of_injective _ wandering, card_range] at hcard
  omega

theorem quadratic_from_preper {β ι : Type} {D : ℕ} {portrait : ℕ → ℕ → Set β}
    {disc hc : β → ℝ} {slope : ℕ → ℕ → ℝ} (hD : 1 ≤ D)
    (arith : QuadraticHalfHeightAndDynatomicInput D portrait disc hc bmSigma slope)
    (f : ι → α → α) (preper : ∀ i, ∃ U : Finset α, U.card ≤ B ∧
      ∀ x, (¬Function.Injective fun j : ℕ => (f i)^[j] x) → x ∈ U)
    (witness : ∀ m n, 1 ≤ n → ∀ y ∈ portrait m n, ∃ (i : ι) (S : Finset α),
      S.card = m + n ∧ ∀ x ∈ S, ¬Function.Injective fun j : ℕ => (f i)^[j] x) :
    {x | ∃ m n, 1 ≤ n ∧ QuadraticRange D m n ∧ x ∈ portrait m n}.Finite := by
  apply theorem11_quadratic_effective_finiteness (B := B) hD arith
  rintro m n hn ⟨y,hy⟩
  obtain ⟨i,S,hS,hs⟩ := witness m n hn y hy
  obtain ⟨U,hU,hu⟩ := preper i
  rw [← hS]
  exact (card_le_card (show S ⊆ U from fun x hx => hu x (hs x hx))).trans hU

end Orbits
