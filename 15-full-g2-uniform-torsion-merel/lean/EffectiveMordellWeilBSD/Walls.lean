module

public import EffectiveMordellWeilBSD.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

abbrev Five := Fin 5 → ℤ

def energy (x : Five) : ℤ := ∑ i, (x i)^2

def parityLattice : Submodule ℤ Five where
  carrier := {x | ∀ i, 2 ∣ x i - x 0}
  add_mem' := by
    intro x y hx hy i
    change 2 ∣ x i + y i - (x 0+y 0)
    have := hx i
    have := hy i
    omega
  zero_mem' := by intro i; simp
  smul_mem' := by
    intro a x hx i
    change 2 ∣ a*x i - a*x 0
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hx i) a

def evenLattice : Submodule ℤ Five where
  carrier := {x | ∀ i, 2 ∣ x i}
  add_mem' := fun hx hy i => dvd_add (hx i) (hy i)
  zero_mem' := fun _ => dvd_zero _
  smul_mem' := fun a _ hx i => dvd_mul_of_dvd_right (hx i) a

theorem oddEnergy {x : Five} (h : x ∈ parityLattice) (ho : ¬ 2 ∣ x 0) :
    5 ≤ energy x := by
  calc
    5 = ∑ _i : Fin 5, (1:ℤ) := by norm_num
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have := h i
      have hx : x i ≤ -1 ∨ 1 ≤ x i := by omega
      rcases hx with h1|h1 <;> nlinarith

theorem fiveMinimum {x : Five} (h : x ∈ parityLattice) (hne : x ≠ 0) :
    4 ≤ energy x := by
  by_cases he : 2 ∣ x 0
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! ha
      exact hne (funext ha)
    have := h i
    have hit : x i ≤ -2 ∨ 2 ≤ x i := by omega
    have hsq : 4 ≤ (x i)^2 := by rcases hit with hh|hh <;> nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun k => x k ^ 2)
      (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i))
  · exact (by decide : (4:ℤ) ≤ 5).trans (oddEnergy h he)

def axis (j : Fin 5) : Five := fun i => if j = i then 2 else 0

theorem shortAxes : LinearIndependent ℤ axis ∧
    ∀ j, axis j ∈ parityLattice ∧ energy (axis j) = 4 := by
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := congrFun ha i
    simp [Finset.sum_apply,axis] at he
    exact he
  intro j
  constructor
  · intro i
    change 2 ∣ (if j=i then 2 else (0:ℤ)) - (if j=0 then 2 else 0)
    split_ifs <;> decide
  · simp [energy,axis,ite_pow]

theorem noShortBasis {S : Set Five}
    (hs : ∀ x ∈ S, x ∈ parityLattice ∧ energy x ≤ 4) :
    Submodule.span ℤ S ≠ parityLattice := by
  have hle : Submodule.span ℤ S ≤ evenLattice := by
    apply Submodule.span_le.mpr
    intro x hx i
    obtain ⟨h,hq⟩ := hs x hx
    have h0 : 2 ∣ x 0 := by
      by_contra hn
      exact absurd (oddEnergy h hn) (by omega)
    have := h i
    change 2 ∣ x i
    omega
  intro he
  rw [he] at hle
  have hc : (fun _ => (1:ℤ)) ∈ parityLattice := by intro i; simp
  have : (2:ℤ) ∣ 1 := hle hc 0
  omega

theorem hexagonal : (1:ℝ)*1 - (1/2)^2 = 3/4 ∧
    (1:ℝ) > (2/Real.sqrt 3)*(3/4)/1 := by
  constructor
  · norm_num
  have h : 0 < Real.sqrt 3 := by positivity
  rw [div_one,div_mul_eq_mul_div,gt_iff_lt,div_lt_iff₀ h]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), h]

theorem productDrop (u c : ℝ) (hc : 0 < c) :
    ∃ t : ℝ, 1 ≤ t ∧ u < c*t := by
  refine ⟨max 1 (u/c+1),le_max_left _ _,?_⟩
  rw [mul_comm, ← div_lt_iff₀ hc]
  exact lt_of_lt_of_le (by linarith : u/c < u/c+1) (le_max_right _ _)

/-- For a cusp parameter t, the twelfth power of the inverse period has
size at least t^6/K while the discriminant is at most t^4. -/
theorem cuspDivergence {K : ℝ} (hk : 0 < K) (M : ℝ) :
    ∃ T : ℝ, ∀ t D W : ℝ, T ≤ t → D ≤ t^4 → t^6 ≤ K*W → 0 ≤ M → M*D < W := by
  refine ⟨max 1 (K*M+1),?_⟩
  intro t D W ht hd hw hm
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have h2 : K*M+1 ≤ t := le_trans (le_max_right _ _) ht
  have h3 : K*M < t^2 := by nlinarith
  apply lt_of_mul_lt_mul_left _ hk.le
  calc
    _ = K*M*D := by ring
    _ ≤ K*M*t^4 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ < t^2*t^4 := mul_lt_mul_of_pos_right h3 (by positivity)
    _ = t^6 := by ring
    _ ≤ K*W := hw

theorem convexityGap {Q ε : ℝ} (hq : 1 < Q) :
    Q^ε < Q^((1:ℝ)/4+ε) :=
  Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)

#print axioms oddEnergy
#print axioms fiveMinimum
#print axioms shortAxes
#print axioms noShortBasis
#print axioms hexagonal
#print axioms productDrop
#print axioms cuspDivergence
#print axioms convexityGap

end EffectiveMordellWeilBSD
