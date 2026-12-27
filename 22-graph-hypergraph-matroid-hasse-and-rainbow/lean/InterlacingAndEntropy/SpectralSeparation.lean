module

public import InterlacingAndEntropy.SpectralCycles
public import InterlacingAndEntropy.SpectralIndependence

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

open SimpleGraph Polynomial

/-- Evaluate the two numerical bounds for the very same adjacency matrix. -/
def inertiaBound (hA : A.IsHermitian) : ℕ :=
  min #{i | 0 ≤ hA.eigenvalues₀ i} #{i | hA.eigenvalues₀ i ≤ 0}

def ratioBound [Nonempty V] (hA : A.IsHermitian) (d : ℝ) : ℝ :=
  let t := hA.eigenvalues₀ (bottomIndex V)
  Fintype.card V * (-t) / (d - t)

theorem inertia_roots (hA : A.IsHermitian) :
    inertiaBound hA =
      min (A.charpoly.roots.filter (fun t => 0 ≤ t)).card
        (A.charpoly.roots.filter (fun t => t ≤ 0)).card := by
  rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.filter_map, Multiset.filter_map,
      Multiset.card_map, Multiset.card_map]
  unfold inertiaBound
  rw [Finset.card_def, Finset.card_def, filter_val, filter_val]
  rfl

theorem bottom_least [Nonempty V] (hA : A.IsHermitian) :
    IsLeast {x | x ∈ A.charpoly.roots} (hA.eigenvalues₀ (bottomIndex V)) := by
  rw [hA.roots_charpoly_eq_eigenvalues₀]
  constructor
  · exact Multiset.mem_map.mpr ⟨bottomIndex V, mem_univ_val _, rfl⟩
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    apply hA.eigenvalues₀_antitone
    change i.val ≤ Fintype.card V - 1
    omega

theorem square_roots : ((cycleGraph 4).adjMatrix ℝ).charpoly.roots =
    ({0} + {0} + {2} + {-2} : Multiset ℝ) := by
  rw [square_poly, ← show C (2 : ℝ) = 2 from map_ofNat C 2,
    roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 X_ne_zero) (X_sub_C_ne_zero (2 : ℝ)))
      (X_add_C_ne_zero (2 : ℝ))),
    roots_mul (by exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)),
    roots_pow, roots_X, roots_X_sub_C, roots_X_add_C, two_smul]

def tau : ℝ := (-1 - Real.sqrt 5) / 2
def rho : ℝ := (-1 + Real.sqrt 5) / 2

theorem golden_signs : tau < -3 / 2 ∧ 0 < rho := by
  have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold tau rho
  constructor <;> linarith

theorem pentagon_roots : ((cycleGraph 5).adjMatrix ℝ).charpoly.roots =
    ({2} + (({tau} + {rho}) + ({tau} + {rho})) : Multiset ℝ) := by
  have hsum : tau + rho = -1 := by unfold tau rho; ring
  have hmul : tau * rho = -1 := by
    unfold tau rho
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have he : (X^2 + X - 1 : ℝ[X]) = (X-C tau) * (X-C rho) := by
    calc
      _ = X^2 - X * C (tau + rho) + C (tau*rho) := by rw [hsum, hmul]; simp [sub_eq_add_neg]
      _ = _ := by rw [map_add, map_mul]; ring
  have hne := mul_ne_zero (X_sub_C_ne_zero tau) (X_sub_C_ne_zero rho)
  rw [pentagon_poly, he, ← show C (2 : ℝ) = 2 from map_ofNat C 2,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero 2 hne)), roots_pow, roots_mul hne,
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C, two_smul]

theorem square_hoffman_better :
    let h := (cycleGraph 4).isHermitian_adjMatrix ℝ
    ratioBound h 2 = 2 ∧ inertiaBound h = 3 ∧ ratioBound h 2 < inertiaBound h := by
  intro h
  have hmin : h.eigenvalues₀ (bottomIndex _) = -2 := by
    apply (bottom_least h).unique
    rw [square_roots]
    constructor
    · simp
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
  have r : ratioBound h 2 = 2 := by norm_num [ratioBound, hmin]
  have i : inertiaBound h = 3 := by
    rw [inertia_roots, square_roots]
    norm_num [Multiset.filter_add, Multiset.filter_singleton]
  exact ⟨r, i, by rw [r, i]; norm_num⟩

theorem pentagon_inertia_better :
    let h := (cycleGraph 5).isHermitian_adjMatrix ℝ
    inertiaBound h = 2 ∧ (inertiaBound h : ℝ) < ratioBound h 2 := by
  intro h
  obtain ⟨ht, hr⟩ := golden_signs
  have ht0 : tau < 0 := by linarith
  have hmin : h.eigenvalues₀ (bottomIndex _) = tau := by
    apply (bottom_least h).unique
    rw [pentagon_roots]
    constructor
    · simp
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
  have i : inertiaBound h = 2 := by
    rw [inertia_roots, pentagon_roots]
    norm_num [Multiset.filter_add, Multiset.filter_singleton, ht0.not_ge, ht0.le, hr.not_ge, hr.le]
  refine ⟨i, ?_⟩
  unfold ratioBound
  simp only [hmin, i, Fintype.card_fin]
  apply (lt_div_iff₀ (by linarith)).mpr
  norm_num
  linarith


/-- Five disjoint copies give strict separation even with integer rounding. -/
def fivePentagons : SimpleGraph (Fin 5 × Fin 5) where
  Adj x y := (cycleGraph 5).Adj x.1 y.1 ∧ x.2 = y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => (cycleGraph 5).loopless.irrefl _ h.1⟩

instance fiveDec : DecidableRel fivePentagons.Adj := fun x y =>
  inferInstanceAs (Decidable ((cycleGraph 5).Adj x.1 y.1 ∧ x.2 = y.2))

theorem five_adj (x y : Fin 5 × Fin 5) : fivePentagons.Adj x y ↔
    (cycleGraph 5).Adj x.1 y.1 ∧ x.2 = y.2 := Iff.rfl

theorem five_regular : fivePentagons.IsRegularOfDegree 2 := by
  intro v
  apply Nat.cast_injective (R := ℝ)
  rw [degree_rows, Fintype.sum_prod_type, ← (cycle_regular 2).degree_eq v.1, degree_rows]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single v.2]
  · simp [adjMatrix_apply, five_adj]
  · intro j _ hj
    simp [adjMatrix_apply, five_adj, Ne.symm hj]
  · simp

theorem five_poly :
    (fivePentagons.adjMatrix ℝ).charpoly = ((cycleGraph 5).adjMatrix ℝ).charpoly ^ 5 := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly, eval_pow, eval_charpoly]
  have he : Matrix.scalar _ x - fivePentagons.adjMatrix ℝ =
      blockDiagonal fun _ : Fin 5 => Matrix.scalar _ x - (cycleGraph 5).adjMatrix ℝ := by
    ext ⟨i,j⟩ ⟨k,m⟩
    by_cases h : j = m
    · subst m
      simp [Matrix.scalar_apply, diagonal_apply, adjMatrix_apply, five_adj]
    · simp [Matrix.scalar_apply, adjMatrix_apply, five_adj, h,
        blockDiagonal_apply]
  rw [he, det_blockDiagonal, prod_const, card_univ, Fintype.card_fin]

theorem rounded_separation :
    let h := fivePentagons.isHermitian_adjMatrix ℝ
    inertiaBound h = 10 ∧ 11 ≤ ratioBound h 2 ∧ ratioBound h 2 < 12 := by
  intro h
  obtain ⟨ht, hr⟩ := golden_signs
  have ht0 : tau < 0 := by linarith
  have hmin : h.eigenvalues₀ (bottomIndex _) = tau := by
    apply (bottom_least h).unique
    rw [five_poly, roots_pow, pentagon_roots]
    constructor
    · norm_num [Multiset.mem_nsmul]
    · intro x hx
      simp [Multiset.mem_nsmul] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
  constructor
  · rw [inertia_roots, five_poly, roots_pow, pentagon_roots]
    norm_num [Multiset.filter_nsmul, Multiset.card_nsmul, Multiset.filter_add,
      Multiset.filter_singleton, ht0.not_ge, ht0.le, hr.not_ge, hr.le]
  · unfold ratioBound
    simp only [hmin, Fintype.card_prod, Fintype.card_fin]
    have hl : (11:ℝ) / 5 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hu : Real.sqrt 5 < 12 / 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    unfold tau
    norm_num
    constructor <;> linarith

end InterlacingAndEntropy.Spectral
