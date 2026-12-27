module
public import ExpandersDiscrepancyAndTucker.WalkSweep
public import ExpandersDiscrepancyAndTucker.WalkTilt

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
variable (P : Chain V)

def unitSlice (V : Type) [Fintype V] : Set (V → ℝ) :=
  {x | ∑ i, x i = 0 ∧ size x = 1}

theorem zero_of_size {x : V → ℝ} (h : size x = 0) : x = 0 := by
  ext i
  have hi : (x i)^2 ≤ size x := single_le_sum (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ _)
  simp only [Pi.zero_apply]
  nlinarith

theorem slice_scale (x : V → ℝ) (hx : ∑ i, x i = 0) (hn : 0 < size x) :
    (fun i => x i / Real.sqrt (size x)) ∈ unitSlice V := by
  constructor
  · rw [← sum_div,hx,zero_div]
  · unfold size at *
    simp only [div_pow,← sum_div]
    rw [Real.sq_sqrt hn.le, div_self hn.ne']

theorem slice_exists [Nontrivial V] : (unitSlice V).Nonempty := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  let x := flag {i} - flag {j}
  have h : ∑ v, x v = 0 := by simp [x,sum_sub_distrib,sum_flag]
  have p : 0 < size x := by
    refine lt_of_le_of_ne (size_nn x) fun e => ?_
    have := congrFun (zero_of_size e.symm) i
    simp [x,flag,hij] at this
  exact ⟨_,slice_scale x h p⟩

theorem compact_slice : IsCompact (unitSlice V) := by
  have cl : IsClosed (unitSlice V) := by
    change IsClosed ({x : V → ℝ | ∑ i, x i = 0} ∩ {x | size x = 1})
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by unfold size; fun_prop) continuous_const
  apply (isCompact_Icc (a := fun _ : V => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset cl
  intro x hx
  have h (i : V) : |x i| ≤ 1 := by
    have hi : (x i)^2 ≤ size x := single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    exact hi.trans_eq hx.2
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

def Eigen (μ : ℝ) : Prop :=
  ∃ x ∈ unitSlice V, ∀ i, P.step x i = μ*x i

theorem eigen_dot {μ : ℝ} (h : P.Eigen μ) :
    ∃ x ∈ unitSlice V, dot x (P.step x) = μ := by
  obtain ⟨x,hx,e⟩ := h
  refine ⟨x,hx,?_⟩
  calc
    _ = μ * size x := by
      simp only [dot,e,size,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = μ := by rw [hx.2,mul_one]

theorem variational [Nontrivial V] (σ : ℝ) :
    ∃ x ∈ unitSlice V, ∀ y, ∑ i, y i = 0 →
      σ*dot y (P.step y) ≤ σ*dot x (P.step x)*size y := by
  have c : Continuous (fun x => σ*dot x (P.step x)) := by unfold dot step; fun_prop
  obtain ⟨x,hx,h⟩ := compact_slice.exists_isMaxOn slice_exists c.continuousOn
  refine ⟨x,hx,fun y hy => ?_⟩
  rcases (size_nn y).eq_or_lt with e|e
  · rw [zero_of_size e.symm]
    simp [dot,size]
  have b : dot (fun i => y i / Real.sqrt (size y)) (P.step (fun i => y i / Real.sqrt (size y))) =
      dot y (P.step y) / size y := by
    have t := (Real.sq_sqrt e.le)
    simp only [dot,step,← mul_div_assoc,← sum_div,div_mul_eq_mul_div,div_div,← sq,t]
  have a := h (slice_scale y hy e)
  simp only [Set.mem_ofPred_eq] at a
  rw [b,← mul_div_assoc,div_le_iff₀ e] at a
  exact a

theorem combine (x y z : V → ℝ) (a b : ℝ) :
    dot (fun i => a*x i+b*y i) z = a*dot x z + b*dot y z := by
  simp [dot,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem dot_swap (x y : V → ℝ) : dot x y = dot y x := by simp [dot,mul_comm]

theorem critical {σ : ℝ} (hs : σ ≠ 0) {x : V → ℝ} (hx : x ∈ unitSlice V)
    (h : ∀ y, ∑ i, y i = 0 → σ*dot y (P.step y) ≤ σ*dot x (P.step x)*size y) :
    P.Eigen (dot x (P.step x)) := by
  let μ := dot x (P.step x)
  let y := fun i => P.step x i - μ * x i
  have hy : ∑ i, y i = 0 := by
    simp only [y,sum_sub_distrib,balance,← mul_sum,hx.1,mul_zero,sub_zero]
  let c := σ * μ * size y - σ * dot y (P.step y)
  let b := σ * (dot y (P.step x) - μ * dot y x)
  have cn : 0 ≤ c := sub_nonneg.mpr (h y hy)
  let z := fun i => (c+1)*x i + b*y i
  have hz : ∑ i, z i = 0 := by
    simp only [z,sum_add_distrib,← mul_sum,hy,hx.1,mul_zero,add_zero]
  have d : size z = (c+1)^2 + 2*(c+1)*b*dot y x + b^2 * size y := by
    rw [← self]
    unfold z
    rw [combine,dot_swap x,dot_swap y,combine,combine,self,self,hx.2,dot_swap x y]
    ring
  have e : dot z (P.step z) = (c+1)^2 * μ +
      2*(c+1)*b*dot y (P.step x) + b^2 * dot y (P.step y) := by
    unfold z μ
    rw [combine,P.adj x,P.adj y,combine,combine,P.adj x y]
    ring
  have rr := h z hz
  rw [d,e] at rr
  have r : (c+2) * b^2 ≤ 0 := by
    have eq : (c+2)*b^2 = (2*(c+1)*b) * (σ*(dot y (P.step x) - μ * dot y x)) -
        b^2 * (σ*μ*size y - σ*dot y (P.step y)) := by
      change (c+2)*b^2 = (2*(c+1)*b)*b-b^2*c
      ring
    rw [eq]
    unfold μ at *
    linarith only [rr]
  have bz : b = 0 := by
    by_contra ne
    exact (not_lt.mpr r) (by positivity)
  have f := (mul_eq_zero.mp bz).resolve_left hs
  have sy : size y = 0 := by
    rw [← self]
    conv_lhs => rhs; unfold y
    simpa only [dot,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm μ] using f
  exact ⟨x,hx,fun i => sub_eq_zero.mp (congrFun (zero_of_size sy) i)⟩

variable [Nontrivial V]

theorem extremes (σ : ℝ) (hs : σ ≠ 0) :
    ∃ m, P.Eigen m ∧ ∀ y, ∑ i, y i = 0 → σ*dot y (P.step y) ≤ σ*m*size y := by
  obtain ⟨x,hx,h⟩ := P.variational σ
  exact ⟨_,P.critical hs hx h,h⟩

theorem second :
    P.Eigen (1-P.gap) ∧ ∀ m, P.Eigen m → m ≤ 1-P.gap := by
  classical
  obtain ⟨m,hm,h⟩ := P.extremes 1 one_ne_zero
  have ub (a : ℝ) (ha : P.Eigen a) : a ≤ 1-P.gap := by
    obtain ⟨x,hx,d⟩ := P.eigen_dot ha
    have g := P.gap_attained x hx.1
    rw [energy,d,hx.2] at g
    linarith
  have b : P.GapBound (1-m) := by
    intro y hy
    rw [energy]
    linarith [h y hy]
  have t : 1-m ≤ P.gap := le_csSup P.gap_bdd b
  exact ⟨(show m = 1-P.gap by linarith [ub m hm]) ▸ hm,ub⟩

theorem spectral_iff {l : ℝ} (hl : 0 ≤ l) :
    Contracts P.step l ↔ ∀ m, P.Eigen m → |m| ≤ l := by
  constructor
  · intro h m hm
    obtain ⟨x,hx,d⟩ := P.eigen_dot hm
    have f := contract_dot hl h x _ hx.1
    simpa [d,hx.2] using f
  intro h
  obtain ⟨a,ha,hi⟩ := P.extremes 1 one_ne_zero
  obtain ⟨b,hb,lo⟩ := P.extremes (-1) (by norm_num)
  have e (x : V → ℝ) (hx : ∑ i, x i = 0) : |dot x (P.step x)| ≤ l*size x := by
    rw [abs_le]
    constructor <;> linarith [hi x hx,lo x hx,
      mul_le_mul_of_nonneg_right (abs_le.mp (h a ha)).2 (size_nn x),
      mul_le_mul_of_nonneg_right (abs_le.mp (h b hb)).1 (size_nn x)]
  intro x hx
  have f (y z : V → ℝ) (hy : ∑ i, y i = 0) (hz : ∑ i, z i = 0) :
      2 * dot y (P.step z) ≤ l * (size y + size z) := by
    apply polar P.adj
    · exact e _ (by simp [sum_add_distrib,hy,hz])
    · exact e _ (by simp [sum_sub_distrib,hy,hz])
  have p : ∑ i, P.step x i = 0 := (P.balance x).trans hx
  rcases hl.eq_or_lt with he|hp
  · have g := f (P.step x) x p hx
    rw [self,← he,zero_mul] at g
    rw [← he]
    linarith
  exact norm_from_pair P.adj hp x (f _ _ (by rw [← mul_sum,hx,mul_zero]) p)

omit [Nontrivial V] in
theorem eigen_unit {m : ℝ} (h : P.Eigen m) : |m| ≤ 1 := by
  obtain ⟨x,hx,d⟩ := P.eigen_dot h
  have h1 : 2*|dot x (P.step x)| ≤ 2*size x := by
    conv_rhs => rw [show 2*size x = _ from (P.marginal (fun i => x i ^ 2)).symm]
    simp only [dot, step, mul_sum]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (P.nn i j)]
    have t : 2*|x i| * |x j| ≤ x i^2+x j^2 := by
      nlinarith [sq_nonneg (|x i| - |x j|),sq_abs (x i),sq_abs (x j)]
    linarith [mul_le_mul_of_nonneg_left t (P.nn i j)]
  rw [d,hx.2] at h1
  linarith

theorem two_sided :
    ∃ m, P.Eigen m ∧ (∀ z, P.Eigen z → m ≤ z) ∧
      let l := max |1-P.gap| |m|
      l ≤ 1 ∧ Contracts P.step l ∧ ∀ u, 0 ≤ u → Contracts P.step u → l ≤ u := by
  obtain ⟨m,hm,h⟩ := P.extremes (-1) (by norm_num)
  have bot (z : ℝ) (hz : P.Eigen z) : m ≤ z := by
    obtain ⟨x,hx,d⟩ := P.eigen_dot hz
    have b := h x hx.1
    rw [d,hx.2] at b
    linarith
  refine ⟨m,hm,bot, max_le (P.eigen_unit P.second.1) (P.eigen_unit hm), ?_, ?_⟩
  · rw [P.spectral_iff (le_max_of_le_right (abs_nonneg m))]
    intro z hz
    rw [abs_le]
    constructor
    · linarith [bot z hz,neg_le_abs m,le_max_right |1-P.gap| |m|]
    · exact (P.second.2 z hz).trans ((le_abs_self _).trans (le_max_left _ _))
  · intro u hu cu
    have b := (P.spectral_iff hu).mp cu
    exact max_le (b _ P.second.1) (b _ hm)

end Chain
end ExpandersDiscrepancyAndTucker.Walk
