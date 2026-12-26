import TwistCompatibility.Genus2.PadicGeneral.Transfer

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Laplacian

open Matrix
local notation "𝔽" => ZMod 2

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
variable [PseudoMetricSpace X] [IsUltrametricDist X]

/-- Over the binary field, subtracting the row sum on the diagonal agrees
with adding it. This convention makes all diagonal input entries irrelevant. -/
def degree (A : Matrix ι ι 𝔽) : ι → 𝔽 := fun i => ∑ j, A i j

def lap (A : Matrix ι ι 𝔽) : Matrix ι ι 𝔽 := A + diagonal (degree A)

theorem lap_add (A B : Matrix ι ι 𝔽) : lap (A+B) = lap A + lap B := by
  have h : degree (A+B) = fun i => degree A i + degree B i := by
    funext i
    simp [degree,Finset.sum_add_distrib]
  rw [lap,h,← diagonal_add,lap,lap,add_add_add_comm]

theorem lap_symm {A : Matrix ι ι 𝔽} (ha : A.IsSymm) : (lap A).IsSymm := by
  change (lap A)ᵀ = lap A
  rw [lap,transpose_add,diagonal_transpose,ha.eq]

theorem lap_sum (A : Matrix ι ι 𝔽) (i : ι) : ∑ j, lap A i j = 0 := by
  simp [lap,degree,diagonal_apply,Finset.sum_add_distrib,CharTwo.add_self_eq_zero]

theorem add_square {A B : Matrix ι ι 𝔽} (h : Commute A B) :
    (A+B)^2 = A^2+B^2 := by
  simp only [sq,add_mul,mul_add,h.eq,add_assoc]
  have ht : B*A+B*A = 0 := by ext; simp [CharTwo.add_self_eq_zero]
  rw [← add_assoc (B*A),ht,zero_add]

theorem fourth_sum {A B : Matrix ι ι 𝔽} (h : Commute A B) (ha : A^4 = A^2) (hb : B^4 = B^2) :
    (A+B)^4 = (A+B)^2 := by
  rw [show 4 = 2*2 by rfl,pow_mul,add_square h,add_square ((h.pow_left 2).pow_right 2),
    ← pow_mul,← pow_mul,ha,hb]

/-- One complete block for each closed ball of a fixed radius. -/
def blocks (r : ι → X) (d : ℝ) : Matrix ι ι 𝔽 :=
  Matrix.of fun i j => if dist (r i) (r j) ≤ d then 1 else 0

omit [Fintype ι] [DecidableEq ι] [IsUltrametricDist X] in
theorem blocks_symm (r : ι → X) (d : ℝ) : (blocks r d).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [blocks,of_apply,dist_comm (r j) (r i)]

omit [Fintype ι] [DecidableEq ι] in
theorem same_row {r : ι → X} {d : ℝ} {i k : ι} (h : dist (r i) (r k) ≤ d) (j : ι) :
    blocks r d k j = blocks r d i j := by
  have hh : dist (r k) (r j) ≤ d ↔ dist (r i) (r j) ≤ d := by
    constructor
    · intro hj
      exact (IsUltrametricDist.dist_triangle_max _ (r k) _).trans (max_le h hj)
    intro hj
    exact (IsUltrametricDist.dist_triangle_max _ (r i) _).trans
      (max_le ((dist_comm _ _).trans_le h) hj)
  simp only [blocks,of_apply,hh]

variable {r : ι → X} {d : ℝ} {A : Matrix ι ι 𝔽}

/-- A matrix supported inside the balls, with its row sum removed, kills
all vectors constant on each ball. -/
theorem kills_blocks (h : ∀ i j, d < dist (r i) (r j) → A i j = 0) :
    lap A * blocks r d = 0 := by
  ext i j
  rw [lap,add_mul,Matrix.add_apply,Matrix.mul_apply,diagonal_mul,Matrix.zero_apply]
  have he (k : ι) : A i k * blocks r d k j = A i k * blocks r d i j := by
    rcases le_or_gt (dist (r i) (r k)) d with hl|hl
    · rw [same_row hl]
    rw [h i k hl,zero_mul,zero_mul]
  simp only [he,← Finset.sum_mul,degree,CharTwo.add_self_eq_zero]

theorem degree_commutes (h : ∀ i j, d < dist (r i) (r j) → A i j = 0) :
    Commute (lap A) (diagonal (degree (blocks r d))) := by
  change lap A * _ = _ * lap A
  ext i j
  rw [mul_diagonal,diagonal_mul]
  rcases le_or_gt (dist (r i) (r j)) d with hl|hl
  · have he : degree (blocks r d) j = degree (blocks r d) i :=
      Finset.sum_congr rfl (fun k _ => same_row hl k)
    rw [he,mul_comm]
  by_cases he : i = j
  · subst j
    rw [mul_comm]
  simp [lap,h i j hl,he]

theorem nested_commute (ha : A.IsSymm) (h : ∀ i j, d < dist (r i) (r j) → A i j = 0) :
    Commute (lap A) (lap (blocks r d)) := by
  have hk := kills_blocks h
  have hk' := congrArg Matrix.transpose hk
  rw [transpose_mul,(blocks_symm r d).eq,(lap_symm ha).eq,transpose_zero] at hk'
  change lap A * _ = _ * lap A
  have hb : lap (blocks r d) = blocks r d + diagonal (degree (blocks r d)) := rfl
  rw [hb,mul_add,add_mul,hk,hk',(degree_commutes h).eq]

theorem blocks_fourth (r : ι → X) (d : ℝ) :
    lap (blocks r d)^4 = lap (blocks r d)^2 := by
  have hs : ∀ i j, d < dist (r i) (r j) → blocks r d i j = 0 :=
    fun i j h => by simp [blocks,h.not_ge]
  have hd : diagonal (degree (blocks r d))^2 = diagonal (degree (blocks r d)) := by
    rw [sq,diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    exact (by decide +kernel : ∀ x : 𝔽, x*x = x) _
  have he : lap (blocks r d)^2 = lap (blocks r d) * diagonal (degree (blocks r d)) := by
    rw [sq]
    conv_lhs => rhs; rw [lap]
    rw [mul_add,kills_blocks hs,zero_add]
  rw [show 4 = 2*2 by rfl,pow_mul,he,(degree_commutes hs).mul_pow,hd,he,
    Matrix.mul_assoc,← sq,hd]

end TwistCompatibility.Genus2.PadicGeneral.Laplacian
