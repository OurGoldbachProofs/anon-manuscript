import TwistCompatibility.Elliptic.Phase

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Finset TwistCompatibility.Upstream.Frequency
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Field K]
variable (D : System ι ο K)

/-- The nonzero restrictions involve only the bottom indices. -/
def accepts (x y : ι → K) : Prop :=
  D.R *ᵥ x = D.a ∧ D.R *ᵥ y = D.b ∧
  ∀ i, D.e i = 0 → (D.W *ᵥ x) i + D.c i ≠ 0 ∨ (D.W *ᵥ y) i + D.d i ≠ 0

def select (S : Finset ι) (x y : ι → K) : ℤ :=
  if ∀ i ∈ S, (D.W *ᵥ x) i + D.c i ≠ 0 ∨ (D.W *ᵥ y) i + D.d i ≠ 0 then 1 else 0

def low : Finset ι := univ.filter fun i => D.e i = 0

def dx (t s : ι → K) := t * D.d + D.Xᵀ *ᵥ s
def dy (t s : ι → K) := t * D.c + D.Yᵀ *ᵥ s

def fx (t s x : ι → K) := x ⬝ᵥ D.dx t s + t ⬝ᵥ D.u
def gy (t s y : ι → K) := y ⬝ᵥ D.dy t s

def bilinearPhase (t s x y : ι → K) :=
  y ⬝ᵥ (D.M t *ᵥ x) + D.fx t s x + D.gy t s y

theorem gy_add (t s x y : ι → K) : D.gy t s (x+y) = D.gy t s x + D.gy t s y :=
  add_dotProduct _ _ _

variable [CharP K 2]
section
variable [Fintype K]

def term (t : ι → K) (z : (ι → K) × (ι → K)) : ℤ :=
  if D.accepts z.1 z.2 then χ (t ⬝ᵥ D.equation z.1 z.2) else 0

def contribution (t : ι → K) := ∑ z, D.term t z

theorem expansion :
    (Nat.card {z // D.good z} : ℤ) * (Fintype.card K : ℤ)^Fintype.card ι =
      ∑ t, D.contribution t := by
  unfold contribution
  rw [sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have he : D.good z ↔ D.accepts z.1 z.2 ∧ D.equation z.1 z.2 = 0 := by
    simp only [good, accepts, and_assoc]
  by_cases h : D.accepts z.1 z.2 <;> simp [he, term, h, orth]

end

theorem squared_term (s t x : ι → K) (A : Matrix ι ι K) (hs : ∀ i, s i ^ 2 = t i) :
    (∑ i, t i * (A *ᵥ x) i ^ 2) = (x ⬝ᵥ (Aᵀ *ᵥ s))^2 := by
  rw [dotProduct_transpose_mulVec, dotProduct, sum_pow_char]
  exact sum_congr rfl fun i _ => by rw [mul_pow, hs]

theorem scalar_phase (t s x y : ι → K) (hs : ∀ i, s i ^ 2 = t i) :
    t ⬝ᵥ D.equation x y =
      y ⬝ᵥ (D.M t *ᵥ x) +
      (x ⬝ᵥ (t * D.d) + (x ⬝ᵥ (D.Xᵀ *ᵥ s))^2 + t ⬝ᵥ D.u) +
      (y ⬝ᵥ (t * D.c) + (y ⬝ᵥ (D.Yᵀ *ᵥ s))^2) := by
  rw [← squared_term s t x D.X hs, ← squared_term s t y D.Y hs]
  simp only [M, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, ← mulVec_mulVec]
  simp only [dotProduct, equation, mulVec_diagonal, Pi.mul_apply, mul_add, sum_add_distrib]
  simp only [mul_left_comm, mul_comm]
  abel

variable [Fintype K]

theorem trace_phase (t s x y : ι → K) (hs : ∀ i, s i ^ 2 = t i) :
    χ (t ⬝ᵥ D.equation x y) = χ (D.bilinearPhase t s x y) := by
  simp only [D.scalar_phase t s x y hs, bilinearPhase, fx, gy, dx, dy, dotProduct_add,
    χ_add, χ_sq]

theorem contribution_eq [Fintype ο] (t s : ι → K) (hs : ∀ i, s i^2 = t i) :
    D.contribution t = gated (D.M t) D.R D.a D.b (D.fx t s) (D.gy t s) (D.select D.low) := by
  rw [contribution, Fintype.sum_prod_type, gated]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [term, D.trace_phase t s x y hs, accepts, select, low, mem_filter, mem_univ,
    true_and, bilinearPhase]
  split_ifs <;> first | ring1 | tauto

end TwistCompatibility.Elliptic.Phase.System
