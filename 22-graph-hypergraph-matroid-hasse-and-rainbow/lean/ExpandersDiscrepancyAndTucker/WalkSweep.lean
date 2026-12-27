module
public import ExpandersDiscrepancyAndTucker.WalkDirichlet

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [Fintype V]

namespace Chain
variable (P : Chain V) [DecidableEq V]

def CutBound (h : ℝ) : Prop :=
  ∀ s : Finset V, 2 * s.card ≤ Fintype.card V → h * s.card ≤ P.flow s sᶜ

def conductance : ℝ := sSup {h | P.CutBound h}

theorem zero_cut : P.CutBound 0 := by
  intro s _
  rw [zero_mul, flow_sum]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => P.nn _ _

theorem test_cut [Nonempty V] {g : ℝ} (hg : P.GapBound g) (hn : 0 ≤ g) :
    P.CutBound (g/2) := by
  intro s hs
  have a := hg _ (total_center (flag s))
  rw [energy_center, flag_energy, flag_var, avg, sum_flag] at a
  have b : (s.card : ℝ) / Fintype.card V ≤ 1/2 := by
    rw [div_le_div_iff₀ count_pos (by norm_num), one_mul, mul_comm]
    exact_mod_cast hs
  linarith [mul_nonneg (show 0 ≤ g * s.card by positivity) (sub_nonneg.mpr b)]

def coarea (f : V → ℝ) := ∑ i, ∑ j, P.w i j * |f i - f j|

theorem coarea_flag (s : Finset V) : P.coarea (flag s) = 2 * P.flow s sᶜ := by
  rw [← flag_energy]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [flag, hi, hj]

theorem sweep {h : ℝ} (cut : P.CutBound h) (s : Finset V)
    (hs : 2 * s.card ≤ Fintype.card V) (f : V → ℝ) (fn : ∀ i, 0 ≤ f i)
    (fs : ∀ i, i ∈ s ↔ 0 < f i) :
    2 * h * ∑ i, f i ≤ P.coarea f := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · have z (i : V) : f i = 0 :=
        le_antisymm (not_lt.mp fun hi => by simpa [he] using (fs i).mpr hi) (fn i)
      simp [z, coarea]
    obtain ⟨a,ha,hm⟩ := s.exists_min_image f hne
    have pos := (fs a).mp ha
    let g := fun i => f i - f a * flag s i
    have gn (i : V) : 0 ≤ g i := by
      by_cases hi : i ∈ s
      · simpa [g,flag,hi] using sub_nonneg.mpr (hm i hi)
      · simpa [g,flag,hi] using fn i
    let t := univ.filter fun i => 0 < g i
    have ts : t ⊂ s := by
      refine ⟨fun i hi => (fs i).mpr ?_, fun hts => ?_⟩
      · have b := (mem_filter.mp hi).2
        dsimp [g] at b
        exact lt_of_le_of_lt (by unfold flag; split <;> positivity) (sub_pos.mp b)
      · have b := (mem_filter.mp (hts ha)).2
        simp [g,flag,ha] at b
    have r := ih t ts ((Nat.mul_le_mul_left _ (card_le_card ts.1)).trans hs)
      g gn (by simp [t])
    have e : P.coarea f = P.coarea g + f a * P.coarea (flag s) := by
      simp only [coarea, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_left_comm (f a), ← mul_add]
      congr 1
      have off (k : V) (hk : k ∉ s) : f k = 0 :=
        le_antisymm (not_lt.mp fun p => hk ((fs k).mpr p)) (fn k)
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · simp [g, flag, hi, hj]
      · simp [g, flag, hi, hj, off j hj, abs_of_nonneg (fn i),
          abs_of_nonneg (sub_nonneg.mpr (hm i hi))]
      · simp [g, flag, hi, hj, off i hi, abs_of_nonneg (fn j),
          abs_of_nonpos (sub_nonpos.mpr (hm j hj))]
      · simp [g, flag, hi, hj]
    simp only [g, sum_sub_distrib, ← mul_sum, sum_flag] at r
    rw [e, coarea_flag]
    linarith [mul_le_mul_of_nonneg_left (cut s hs) pos.le]

theorem sweep_sq {h : ℝ} (cut : P.CutBound h) (hn : 0 ≤ h) (x : V → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : 2 * #{i | 0 < x i} ≤ Fintype.card V) :
    h^2 * size x ≤ P.dirichlet x := by
  have a := P.sweep cut _ hs (fun i => x i ^ 2) (fun i => sq_nonneg _)
    (by intro i; simp [sq_pos_iff, (hx i).lt_iff_ne'])
  have e : h * P.coarea (fun i => x i ^ 2) ≤
      P.dirichlet x + h^2 / 2 * (2 * size x) := by
    rw [show 2 * size x = _ from (P.marginal (fun i => x i ^ 2)).symm]
    simp only [coarea, dirichlet, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_left_comm h, mul_left_comm (h^2/2), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.nn _ _)
    generalize x i = u
    generalize x j = v
    rcases le_total 0 (u^2 - v^2) with hv|hv
    · rw [abs_of_nonneg hv]
      nlinarith [sq_nonneg (u-v-h*(u+v)/2), sq_nonneg (h*(u-v))]
    · rw [abs_of_nonpos hv]
      nlinarith [sq_nonneg (u-v+h*(u+v)/2), sq_nonneg (h*(u-v))]
  unfold size at *
  linarith [mul_le_mul_of_nonneg_left a hn]

omit [DecidableEq V] in
theorem median [Nonempty V] (x : V → ℝ) :
    ∃ m : ℝ, 2 * #{i | m < x i} ≤ Fintype.card V ∧ 2 * #{i ∈ (univ : Finset V) | x i < m} ≤ Fintype.card V := by
  let s := univ.filter (fun a => Fintype.card V ≤ 2 * #{i ∈ (univ : Finset V) | x i ≤ x a})
  obtain ⟨b,_,hb⟩ := univ.exists_max_image x univ_nonempty
  have bs : b ∈ s := by
    have eq : {i ∈ (univ : Finset V) | x i ≤ x b} = (univ : Finset V) := filter_true_of_mem hb
    simp [s,eq]; omega
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image x ⟨b,bs⟩
  refine ⟨x a, ?_, ?_⟩
  · have c := card_filter_add_card_filter_not (s := univ) (fun i => x i ≤ x a)
    simp only [not_le, card_univ] at c
    have ha' := (mem_filter.mp ha).2
    omega
  · by_contra! h
    have hn : {i ∈ (univ : Finset V) | x i < x a}.Nonempty := card_pos.mp (by omega)
    obtain ⟨j,hj,hm⟩ := exists_max_image _ x hn
    have sb : {i ∈ (univ : Finset V) | x i < x a} ⊆ {i ∈ (univ : Finset V) | x i ≤ x j} :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,hm i hi⟩
    exact (not_le.mpr (mem_filter.mp hj).2) (hmin j
      (mem_filter.mpr ⟨mem_univ _, h.le.trans (Nat.mul_le_mul_left 2 (card_le_card sb))⟩))

theorem sweep_gap [Nonempty V] {h : ℝ} (cut : P.CutBound h) (hn : 0 ≤ h) :
    P.GapBound (h^2/2) := by
  intro x hx
  obtain ⟨m,hm,hm'⟩ := median x
  let f i := max (x i - m) 0
  let g i := max (m - x i) 0
  have a := P.sweep_sq cut hn f (fun i => le_max_right _ _) (by simpa [f] using hm)
  have b := P.sweep_sq cut hn g (fun i => le_max_right _ _) (by simpa [g] using hm')
  have e : P.dirichlet f + P.dirichlet g ≤ P.dirichlet x := by
    simp only [dirichlet, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.nn _ _)
    dsimp [f,g]
    rcases le_total (x i) m with hi|hi <;> rcases le_total (x j) m with hj|hj <;>
      simp [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi),
        max_eq_left (sub_nonneg.mpr hj), max_eq_right (sub_nonpos.mpr hj)] <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
  have d : size x ≤ size f + size g := by
    have eq : size f + size g = ∑ i, (x i - m)^2 := by
      rw [size, size, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      dsimp [f,g]
      rcases le_total (x i) m with hi|hi <;>
        simp [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi)]
      ring
    rw [eq]
    simp only [size, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hx,
      mul_zero, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg h)]



omit [DecidableEq V] in
theorem small_one [Nontrivial V] (i : V) :
    2 * ({i} : Finset V).card ≤ Fintype.card V := by
  have := Fintype.one_lt_card (α := V)
  simp only [card_singleton]
  omega

theorem cut_bdd [Nontrivial V] : BddAbove {h | P.CutBound h} := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  refine ⟨P.flow {i} {i}ᶜ, fun h (hh : P.CutBound h) => ?_⟩
  simpa using hh {i} (small_one i)

theorem gap_bdd [Nontrivial V] : BddAbove {g | P.GapBound g} := by
  obtain ⟨b,hb⟩ := P.cut_bdd
  refine ⟨2 * max 0 b, fun g (hg : P.GapBound g) => ?_⟩
  rcases le_total g 0 with hn|hn
  · linarith [le_max_left (0:ℝ) b]
  · have a : g/2 ≤ b := hb (P.test_cut hg hn)
    linarith [le_max_right (0:ℝ) b]

theorem cut_attained [Nontrivial V] : P.CutBound P.conductance := by
  intro s hs
  by_cases he : s.card = 0
  · simpa [he] using P.zero_cut s hs
  rw [← le_div_iff₀ (by positivity)]
  exact csSup_le ⟨0,P.zero_cut⟩ fun _ (hh : P.CutBound _) =>
    (le_div_iff₀ (by positivity)).mpr (hh s hs)

omit [DecidableEq V] in
theorem gap_attained [Nontrivial V] : P.GapBound P.gap := by
  intro x hx
  rcases (size_nn x).eq_or_lt with he|hp
  · simpa [← he] using P.zero_gap x hx
  rw [mul_comm 2, mul_assoc, ← le_div_iff₀ (by positivity)]
  refine csSup_le ⟨0,P.zero_gap⟩ fun g (hg : P.GapBound _) => ?_
  rw [le_div_iff₀ (by positivity), ← mul_assoc, mul_comm g]
  exact hg x hx

theorem cheeger [Nontrivial V] :
    P.gap / 2 ≤ P.conductance ∧ P.conductance ≤ Real.sqrt (2 * P.gap) := by
  have ga : 0 ≤ P.gap := le_csSup P.gap_bdd P.zero_gap
  have cu : 0 ≤ P.conductance := le_csSup P.cut_bdd P.zero_cut
  refine ⟨le_csSup P.cut_bdd (P.test_cut P.gap_attained ga), ?_⟩
  rw [Real.le_sqrt cu (by positivity)]
  have h : P.conductance^2 / 2 ≤ P.gap :=
    le_csSup P.gap_bdd (P.sweep_gap P.cut_attained cu)
  linarith

end Chain
end ExpandersDiscrepancyAndTucker.Walk
