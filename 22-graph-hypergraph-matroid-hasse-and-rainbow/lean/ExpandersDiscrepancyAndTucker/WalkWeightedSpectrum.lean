module
public import ExpandersDiscrepancyAndTucker.WalkVolumes

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk.Network

variable {V : Type} [Fintype V] (P : Network V)

def step (x : V → ℝ) (i : V) := (∑ j, P.w i j * x j) / P.deg i

def pair (x y : V → ℝ) : ℝ := ∑ i, P.deg i * x i * y i

theorem posD (i : V) : 0 < P.deg i := P.pos i

theorem balance (x : V → ℝ) : P.mass (P.step x) = P.mass x := by
  simp only [mass, step, mul_div_cancel₀ _ (P.posD _).ne']
  rw [sum_comm]
  simp only [deg,← sum_mul]
  exact sum_congr rfl fun i _ => congrArg (· * x i) (sum_congr rfl fun j _ => P.sym j i)

theorem pair_sum (x y : V → ℝ) :
    P.pair x (P.step y) = ∑ i, ∑ j, x i * (P.w i j * y j) := by
  simp only [pair,step,← mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (P.deg i),mul_assoc,mul_div_cancel₀ _ (P.posD i).ne']

theorem adj (x y : V → ℝ) : P.pair x (P.step y) = P.pair y (P.step x) := by
  rw [pair_sum,pair_sum,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [P.sym j i]
  ring

theorem energy (x : V → ℝ) :
    P.dirichlet x = 2*(P.normSq x - P.pair x (P.step x)) := by
  rw [mul_sub, show 2 * P.normSq x = _ from (P.marginal (fun i => x i ^ 2)).symm,pair_sum]
  simp only [dirichlet,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem norm_nn (x : V → ℝ) : 0 ≤ P.normSq x :=
  sum_nonneg fun i _ => mul_nonneg (P.posD i).le (sq_nonneg _)

theorem coord (x : V → ℝ) (i : V) : P.deg i * x i ^ 2 ≤ P.normSq x :=
  single_le_sum (f := fun j => P.deg j * x j ^ 2)
    (fun j _ => mul_nonneg (P.posD j).le (sq_nonneg _)) (mem_univ i)

theorem zero_of_norm {x : V → ℝ} (h : P.normSq x = 0) : x = 0 := by
  ext i
  have hi := (P.coord x i).trans_eq h
  exact by_contra fun e => (mul_pos (P.posD i) (sq_pos_of_ne_zero e)).not_ge hi

def unitSlice := {x : V → ℝ | P.mass x = 0 ∧ P.normSq x = 1}

theorem slice_scale (x : V → ℝ) (hx : P.mass x = 0) (hn : 0 < P.normSq x) :
    (fun i => x i / Real.sqrt (P.normSq x)) ∈ P.unitSlice := by
  constructor
  · unfold mass at *
    simp only [← mul_div_assoc,← sum_div,hx,zero_div]
  · unfold normSq mass at *
    simp only [div_pow,← mul_div_assoc,← sum_div]
    rw [Real.sq_sqrt hn.le, div_self hn.ne']

theorem slice_exists [Nontrivial V] : P.unitSlice.Nonempty := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  let x := fun v => (Chain.flag {i} v - Chain.flag {j} v) / P.deg v
  have h : P.mass x = 0 := by
    simp only [mass,x,mul_div_cancel₀ _ (P.posD _).ne', sum_sub_distrib, Chain.sum_flag,
      card_singleton,sub_self]
  have p : 0 < P.normSq x := by
    refine lt_of_le_of_ne (P.norm_nn x) fun e => ?_
    have := congrFun (P.zero_of_norm e.symm) i
    simp [x,Chain.flag,hij,(P.posD i).ne'] at this
  exact ⟨_,P.slice_scale x h p⟩

theorem compact_slice : IsCompact P.unitSlice := by
  have cl : IsClosed P.unitSlice := by
    change IsClosed ({x : V → ℝ | P.mass x = 0} ∩ {x | P.normSq x = 1})
    apply IsClosed.inter
    · exact isClosed_eq (by unfold mass; fun_prop) continuous_const
    · exact isClosed_eq (by unfold normSq mass; fun_prop) continuous_const
  let R := fun i => Real.sqrt (1 / P.deg i)
  apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset cl
  intro x hx
  have h (i : V) : |x i| ≤ R i := by
    unfold R
    rw [Real.le_sqrt (abs_nonneg _) (div_nonneg zero_le_one (P.posD i).le),
      sq_abs, le_div_iff₀ (P.posD i), mul_comm]
    exact (P.coord x i).trans_eq hx.2
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

def Eigen (μ : ℝ) := ∃ x ∈ P.unitSlice, ∀ i, P.step x i = μ*x i

theorem self (x : V → ℝ) : P.pair x x = P.normSq x := by
  simp [pair,normSq,mass,sq,mul_assoc]

theorem combine (x y z : V → ℝ) (a b : ℝ) :
    P.pair (fun i => a*x i+b*y i) z = a*P.pair x z + b*P.pair y z := by
  simp only [pair,mul_add,add_mul,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem swap (x y : V → ℝ) : P.pair x y = P.pair y x := by
  exact sum_congr rfl fun i _ => by ring

theorem variational [Nontrivial V] :
    ∃ x ∈ P.unitSlice, ∀ y, P.mass y = 0 →
      P.pair y (P.step y) ≤ P.pair x (P.step x)*P.normSq y := by
  have c : Continuous (fun x => P.pair x (P.step x)) := by unfold pair step; fun_prop (disch := exact (P.posD _).ne')
  obtain ⟨x,hx,h⟩ := P.compact_slice.exists_isMaxOn P.slice_exists c.continuousOn
  refine ⟨x,hx,fun y hy => ?_⟩
  rcases (P.norm_nn y).eq_or_lt with e|e
  · rw [P.zero_of_norm e.symm]
    simp [pair,normSq,mass]
  have b : P.pair (fun i => y i / Real.sqrt (P.normSq y)) (P.step (fun i => y i / Real.sqrt (P.normSq y))) =
      P.pair y (P.step y) / P.normSq y := by
    rw [pair_sum,pair_sum]
    have t := Real.sq_sqrt e.le
    simp only [← mul_div_assoc,← sum_div,div_mul_eq_mul_div,div_div,← sq,t]
  have a := h (P.slice_scale y hy e)
  simp only [Set.mem_ofPred_eq] at a
  rw [b,div_le_iff₀ e] at a
  exact a

theorem critical {x : V → ℝ} (hx : x ∈ P.unitSlice)
    (h : ∀ y, P.mass y = 0 → P.pair y (P.step y) ≤ P.pair x (P.step x)*P.normSq y) :
    P.Eigen (P.pair x (P.step x)) := by
  let μ := P.pair x (P.step x)
  let y := fun i => P.step x i - μ * x i
  have hy : P.mass y = 0 := by
    have f (i : V) : P.deg i * y i = P.deg i * P.step x i - μ * (P.deg i*x i) := by unfold y; ring
    simp only [mass,f,sum_sub_distrib,← mul_sum]
    change P.mass (P.step x) - μ * P.mass x = 0
    rw [balance,hx.1,mul_zero,sub_zero]
  let c := μ * P.normSq y - P.pair y (P.step y)
  let b := P.pair y (P.step x) - μ * P.pair y x
  have cn : 0 ≤ c := sub_nonneg.mpr (h y hy)
  let z := fun i => (c+1)*x i + b*y i
  have hz : P.mass z = 0 := by
    have f (i : V) : P.deg i * z i = (c+1) * (P.deg i * x i) + b * (P.deg i * y i) := by unfold z; ring
    simp only [mass,f,sum_add_distrib,← mul_sum]
    change (c+1)*P.mass x + b*P.mass y = 0
    rw [hx.1,hy,mul_zero,mul_zero,add_zero]
  have d : P.normSq z = (c+1)^2 + 2*(c+1)*b*P.pair y x + b^2 * P.normSq y := by
    rw [← self]
    unfold z
    rw [combine,P.swap x,P.swap y,combine,combine,self,self,hx.2,P.swap x y]
    ring
  have e : P.pair z (P.step z) = (c+1)^2 * μ +
      2*(c+1)*b*P.pair y (P.step x) + b^2 * P.pair y (P.step y) := by
    unfold z μ
    rw [combine,P.adj x,P.adj y,combine,combine,P.adj x y]
    ring
  have rr := h z hz
  rw [d,e] at rr
  have r : (c+2) * b^2 ≤ 0 := by
    have eq : (c+2)*b^2 = (2*(c+1)*b) * (P.pair y (P.step x) - μ * P.pair y x) -
        b^2 * (μ*P.normSq y - P.pair y (P.step y)) := by
      change (c+2)*b^2 = (2*(c+1)*b)*b-b^2*c
      ring
    rw [eq]
    unfold μ at *
    linarith only [rr]
  have bz : b = 0 := by
    by_contra ne
    exact (not_lt.mpr r) (mul_pos (by linarith : 0 < c+2) (sq_pos_of_ne_zero ne))
  have sy : P.normSq y = 0 := by
    rw [← self]
    conv_lhs => rhs; unfold y
    simpa only [b,pair,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm μ] using bz
  exact ⟨x,hx,fun i => sub_eq_zero.mp (congrFun (P.zero_of_norm sy) i)⟩

theorem second [Nontrivial V] :
    P.Eigen (1-P.gap) ∧ ∀ m, P.Eigen m → m ≤ 1-P.gap := by
  classical
  obtain ⟨x,hx,h⟩ := P.variational
  have ub (a : ℝ) (ha : P.Eigen a) : a ≤ 1-P.gap := by
    obtain ⟨y,hy,d⟩ := ha
    have f : P.pair y (P.step y) = a := by
      calc
        _ = a * P.normSq y := by
          simp only [pair,d,normSq,mass,mul_sum]
          exact sum_congr rfl fun i _ => by ring
        _ = a := by rw [hy.2,mul_one]
    have g := P.gap_attained y hy.1
    rw [energy,f,hy.2] at g
    linarith
  have b : P.GapBound (1-P.pair x (P.step x)) := by
    intro y hy
    rw [energy]
    linarith [h y hy]
  have t : 1-P.pair x (P.step x) ≤ P.gap := le_csSup P.gap_bdd b
  have k := P.critical hx h
  exact ⟨(show P.pair x (P.step x) = 1-P.gap by linarith [ub _ k]) ▸ k,ub⟩


end ExpandersDiscrepancyAndTucker.Walk.Network
