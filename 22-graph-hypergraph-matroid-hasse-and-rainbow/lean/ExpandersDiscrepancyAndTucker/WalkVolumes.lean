module
public import ExpandersDiscrepancyAndTucker.WalkSpectrum

/-! Volume normalization for symmetric weights of nonconstant positive degree. -/
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

structure Network (V : Type) [Fintype V] where
  w : V → V → ℝ
  nn : ∀ i j, 0 ≤ w i j
  sym : ∀ i j, w i j = w j i
  pos : ∀ i, 0 < ∑ j, w i j

namespace Network
open Chain
variable {V : Type} [Fintype V] (P : Network V) [DecidableEq V]

def deg (i : V) := ∑ j, P.w i j
def vol (s : Finset V) := ∑ i ∈ s, P.deg i
def mass (x : V → ℝ) := ∑ i, P.deg i * x i
def normSq (x : V → ℝ) := P.mass (fun i => x i^2)
def dirichlet (x : V → ℝ) := ∑ i, ∑ j, P.w i j * (x i - x j)^2
def coarea (f : V → ℝ) := ∑ i, ∑ j, P.w i j * |f i - f j|
def cut (s : Finset V) := ∑ i ∈ s, ∑ j ∈ sᶜ, P.w i j
def CutBound (h : ℝ) := ∀ s, 2 * P.vol s ≤ P.vol univ → h * P.vol s ≤ P.cut s
def GapBound (g : ℝ) := ∀ x, P.mass x = 0 → 2*g*P.normSq x ≤ P.dirichlet x
def gap := sSup {g | P.GapBound g}
def conductance := sSup {h | P.CutBound h}

omit [DecidableEq V] in
theorem vol_pos {s : Finset V} (hs : s.Nonempty) : 0 < P.vol s :=
  sum_pos (fun i _ => P.pos i) hs

omit [DecidableEq V] in
theorem mono {s t : Finset V} (h : s ⊆ t) : P.vol s ≤ P.vol t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (P.pos i).le)

theorem vol_flag (s : Finset V) : P.mass (flag s) = P.vol s := by
  simp [mass,flag,vol]

omit [DecidableEq V] in
theorem marginal (x : V → ℝ) :
    ∑ i, ∑ j, P.w i j * (x i + x j) = 2 * P.mass x := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_comm (f := fun i j => P.w i j * x j)]
  have c (j : V) : ∑ i, P.w i j = P.deg j := sum_congr rfl fun i _ => P.sym i j
  simp only [← sum_mul, c, two_mul, mass, deg]

theorem coarea_flag (s : Finset V) : P.coarea (flag s) = 2 * P.cut s := by
  let a := fun i j => P.w i j * flag s i * flag sᶜ j
  have e : ∑ i, ∑ j, a i j = P.cut s := by
    rw [cut, ← univ_inter s, ← sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · simp only [a, flag, hi, ↓reduceIte, mul_one, mul_ite, mul_zero, sum_ite_mem, univ_inter]
    · simp [a,flag,hi]
  rw [two_mul,← e]
  conv_rhs => rhs; rw [sum_comm]
  simp only [coarea,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  dsimp [a]
  rw [P.sym j i]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [flag,hi,hj]

theorem test_cut [Nonempty V] {g : ℝ} (hg : P.GapBound g) (hn : 0 ≤ g) :
    P.CutBound (g/2) := by
  intro s hs
  let m := P.vol s / P.vol univ
  have pn := P.vol_pos univ_nonempty
  have eq : P.vol univ * m = P.vol s := mul_div_cancel₀ _ pn.ne'
  have q : m ≤ 1/2 := by unfold m; rw [div_le_div_iff₀ pn (by norm_num)]; linarith
  let f := fun i => flag s i - m
  have z : P.mass f = 0 := by
    simp only [f,mass,mul_sub,sum_sub_distrib,← sum_mul]
    change P.mass (flag s) - P.vol univ*m = 0
    rw [vol_flag,eq,sub_self]
  have n : P.normSq f = P.vol s * (1-m) := by
    have e (i : V) : P.deg i * f i^2 =
        P.deg i * flag s i * (1-2*m) + P.deg i * m^2 := by
      by_cases h : i ∈ s <;> simp [f,flag,h]
      ring
    simp only [normSq,mass,e,sum_add_distrib,← sum_mul]
    change P.mass (flag s) * _ + P.vol univ*m^2 = _
    rw [vol_flag]
    linarith [congrArg (· * m) eq]
  have a : P.dirichlet f = 2*P.cut s := by
    rw [← P.coarea_flag]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [f,flag,hi,hj]
    ring
  have k := hg f z
  rw [n,a] at k
  have nn : 0 ≤ P.vol s := sum_nonneg fun i _ => (P.pos i).le
  linarith [mul_nonneg (mul_nonneg hn nn) (sub_nonneg.mpr q)]


theorem sweep {h : ℝ} (cut : P.CutBound h) (s : Finset V)
    (hs : 2 * P.vol s ≤ P.vol univ) (f : V → ℝ) (fn : ∀ i, 0 ≤ f i)
    (fs : ∀ i, i ∈ s ↔ 0 < f i) :
    2 * h * P.mass f ≤ P.coarea f := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · have z (i : V) : f i = 0 :=
        le_antisymm (not_lt.mp fun hi => by simpa [he] using (fs i).mpr hi) (fn i)
      simp [mass,z, coarea]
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
    have r := ih t ts ((mul_le_mul_of_nonneg_left (P.mono ts.1) (by norm_num : (0:ℝ) ≤ 2)).trans hs)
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
    have gmass : P.mass g = P.mass f - f a * P.vol s := by
      rw [← vol_flag]
      simp only [mass, g, mul_sub, sum_sub_distrib, mul_left_comm (P.deg _) (f a), mul_sum]
    rw [gmass] at r
    rw [e, coarea_flag]
    linarith [mul_le_mul_of_nonneg_left (cut s hs) pos.le]

theorem sweep_sq {h : ℝ} (cut : P.CutBound h) (hn : 0 ≤ h) (x : V → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : 2 * P.vol {i ∈ (univ : Finset V) | 0 < x i} ≤ P.vol univ) :
    h^2 * P.normSq x ≤ P.dirichlet x := by
  have a := P.sweep cut _ hs (fun i => x i ^ 2) (fun i => sq_nonneg _)
    (by intro i; simp [sq_pos_iff, (hx i).lt_iff_ne'])
  have e : h * P.coarea (fun i => x i ^ 2) ≤
      P.dirichlet x + h^2 / 2 * (2 * P.normSq x) := by
    rw [show 2 * P.normSq x = _ from (P.marginal (fun i => x i ^ 2)).symm]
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
  unfold normSq at *
  linarith [mul_le_mul_of_nonneg_left a hn]

omit [DecidableEq V] in
theorem median [Nonempty V] (x : V → ℝ) :
    ∃ m : ℝ, 2 * P.vol {i ∈ (univ : Finset V) | m < x i} ≤ P.vol univ ∧ 2 * P.vol {i ∈ (univ : Finset V) | x i < m} ≤ P.vol univ := by
  let s := univ.filter (fun a => P.vol univ ≤ 2 * P.vol {i ∈ (univ : Finset V) | x i ≤ x a})
  obtain ⟨b,_,hb⟩ := univ.exists_max_image x univ_nonempty
  have pn := P.vol_pos univ_nonempty
  have bs : b ∈ s := by
    have eq : {i ∈ (univ : Finset V) | x i ≤ x b} = univ := filter_true_of_mem hb
    simp only [s,mem_filter,mem_univ,true_and,eq]; linarith
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image x ⟨b,bs⟩
  refine ⟨x a, ?_, ?_⟩
  · have c : P.vol {i ∈ (univ : Finset V) | x i ≤ x a} + P.vol {i ∈ (univ : Finset V) | x a < x i} = P.vol univ := by
      simpa only [not_le,vol] using sum_filter_add_sum_filter_not univ (fun i => x i ≤ x a) P.deg
    have ha' := (mem_filter.mp ha).2
    linarith
  · by_contra! h
    have hn : {i ∈ (univ : Finset V) | x i < x a}.Nonempty := by
      by_contra! he
      have z : P.vol {i ∈ (univ : Finset V) | x i < x a} = 0 := by rw [he]; simp [vol]
      linarith
    obtain ⟨j,hj,hm⟩ := exists_max_image _ x hn
    have sb : {i ∈ (univ : Finset V) | x i < x a} ⊆ {i ∈ (univ : Finset V) | x i ≤ x j} :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,hm i hi⟩
    exact (not_le.mpr (mem_filter.mp hj).2) (hmin j
      (mem_filter.mpr ⟨mem_univ _, h.le.trans (mul_le_mul_of_nonneg_left (P.mono sb) (by norm_num))⟩))


theorem sweep_gap [Nonempty V] {h : ℝ} (cut : P.CutBound h) (hn : 0 ≤ h) :
    P.GapBound (h^2/2) := by
  intro x hx
  obtain ⟨m,hm,hm'⟩ := P.median x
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
  have d : P.normSq x ≤ P.normSq f + P.normSq g := by
    have eq : P.normSq f + P.normSq g = ∑ i, P.deg i * (x i - m)^2 := by
      simp only [normSq,mass,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_add]
      congr 1
      dsimp [f,g]
      rcases le_total (x i) m with hi|hi <;>
        simp [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi)]
      ring
    rw [eq]
    have eq2 (i : V) : P.deg i * (x i - m)^2 =
        P.deg i * x i^2 - P.deg i * x i * (2*m) + P.deg i * m^2 := by ring
    simp only [eq2,sum_add_distrib,sum_sub_distrib,← sum_mul]
    change P.normSq x ≤ P.normSq x - P.mass x * (2*m) + P.vol univ * m^2
    rw [hx, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (P.vol_pos univ_nonempty).le (sq_nonneg _))
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg h)]





theorem zero_cut : P.CutBound 0 := by
  intro s _
  rw [zero_mul]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => P.nn _ _

omit [DecidableEq V] in
theorem zero_gap : P.GapBound 0 := by
  intro x _
  rw [mul_zero,zero_mul]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (P.nn _ _) (sq_nonneg _)

variable [Nontrivial V]

theorem small_side : ∃ s : Finset V, s.Nonempty ∧ 2*P.vol s ≤ P.vol univ := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  rcases le_total (2 * P.vol {i}) (P.vol univ) with h|h
  · exact ⟨_,singleton_nonempty _,h⟩
  have b : P.vol {i} + P.vol ({i} : Finset V)ᶜ = P.vol univ := sum_add_sum_compl _ _
  exact ⟨({i} : Finset V)ᶜ,⟨j,by simp [Ne.symm hij]⟩, by linarith⟩

theorem cut_bdd : BddAbove {h | P.CutBound h} := by
  obtain ⟨s,hn,h⟩ := P.small_side
  exact ⟨P.cut s / P.vol s, fun _ (hc : P.CutBound _) =>
    (le_div_iff₀ (P.vol_pos hn)).mpr (hc s h)⟩

theorem gap_bdd : BddAbove {g | P.GapBound g} := by
  obtain ⟨b,hb⟩ := P.cut_bdd
  refine ⟨2 * max 0 b, fun g (hg : P.GapBound g) => ?_⟩
  rcases le_total g 0 with hn|hn
  · linarith [le_max_left (0:ℝ) b]
  · have a : g/2 ≤ b := hb (P.test_cut hg hn)
    linarith [le_max_right (0:ℝ) b]

omit [Nontrivial V] in
theorem cut_attained : P.CutBound P.conductance := by
  intro s hs
  rcases s.eq_empty_or_nonempty with he|hn
  · simp [he,vol,cut]
  rw [← le_div_iff₀ (P.vol_pos hn)]
  exact csSup_le ⟨0,P.zero_cut⟩ fun _ (hh : P.CutBound _) =>
    (le_div_iff₀ (P.vol_pos hn)).mpr (hh s hs)

omit [DecidableEq V] [Nontrivial V] in
theorem gap_attained : P.GapBound P.gap := by
  intro x hx
  have z : 0 ≤ P.normSq x := sum_nonneg fun i _ => mul_nonneg (P.pos i).le (sq_nonneg _)
  rcases z.eq_or_lt with he|hp
  · simpa [← he] using P.zero_gap x hx
  rw [mul_comm 2, mul_assoc, ← le_div_iff₀ (by positivity)]
  refine csSup_le ⟨0,P.zero_gap⟩ fun g (hg : P.GapBound _) => ?_
  rw [le_div_iff₀ (by positivity), ← mul_assoc, mul_comm g]
  exact hg x hx

theorem cheeger :
    P.gap / 2 ≤ P.conductance ∧ P.conductance ≤ Real.sqrt (2 * P.gap) := by
  have ga : 0 ≤ P.gap := le_csSup P.gap_bdd P.zero_gap
  have cu : 0 ≤ P.conductance := le_csSup P.cut_bdd P.zero_cut
  refine ⟨le_csSup P.cut_bdd (P.test_cut P.gap_attained ga), ?_⟩
  rw [Real.le_sqrt cu (by positivity)]
  have h : P.conductance^2 / 2 ≤ P.gap :=
    le_csSup P.gap_bdd (P.sweep_gap P.cut_attained cu)
  linarith

end Network
end ExpandersDiscrepancyAndTucker.Walk
