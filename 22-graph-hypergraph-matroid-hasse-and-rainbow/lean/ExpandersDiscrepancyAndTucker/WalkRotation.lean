module
public import ExpandersDiscrepancyAndTucker.WalkTilt

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} {D B : Type}

structure Rotation (V D : Type) where
  rot : V × D → V × D
  undo : Function.Involutive rot

namespace Rotation

variable (G : Rotation V D) (H : Rotation D B)

def squareMove (z : V × D × D) : V × D × D :=
  let a := G.rot (z.1, z.2.1)
  let b := G.rot (a.1, z.2.2)
  (b.1, b.2, a.2)

def square : Rotation V (D × D) where
  rot := G.squareMove
  undo := by
    rintro ⟨v, i, j⟩
    simp [squareMove, G.undo _]

def cross (z : (V × D) × B × B) : (V × D) × B × B :=
  let a := H.rot (z.1.2, z.2.1)
  let b := G.rot (z.1.1, a.1)
  let c := H.rot (b.2, z.2.2)
  ((b.1,c.1),c.2,a.2)

def zigzag : Rotation (V × D) (B × B) where
  rot := G.cross H
  undo := by
    rintro ⟨⟨v, d⟩, i, j⟩
    simp [cross, G.undo _, H.undo _]

def perm : Equiv.Perm (V × D) := ⟨G.rot, G.rot, G.undo, G.undo⟩

def swap (x : V × D → ℝ) (z : V × D) := x (G.rot z)

variable [Fintype V] [Fintype D] [Fintype B]

theorem permute (f : V × D → ℝ) : ∑ z, f (G.rot z) = ∑ z, f z :=
  Equiv.sum_comp G.perm f

theorem isometry (x : V × D → ℝ) : size (G.swap x) = size x :=
  G.permute (fun z => x z ^ 2)

theorem swap_adj : SymOp G.swap := by
  intro x y
  unfold dot swap
  conv_lhs => rw [← G.permute]
  simp [G.undo _, mul_comm]

def walk (x : V → ℝ) (v : V) := avg (fun d => x (G.rot (v,d)).1)

def block (x : V × D → ℝ) (z : V × D) := H.walk (fun d => x (z.1,d)) z.2

theorem walk_adj : SymOp G.walk := by
  intro x y
  have h := G.swap_adj (fun z => x z.1) (fun z => y z.1)
  simp only [dot, swap, Fintype.sum_prod_type] at h
  simp only [walk,dot,avg,← mul_div_assoc, mul_sum, ← sum_div]
  rw [h]

theorem block_adj : SymOp (H.block (V := V)) := by
  intro x y
  simp only [dot,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => H.walk_adj (fun d => x (i,d)) (fun d => y (i,d))

omit [Fintype V] in
theorem square_walk (x : V → ℝ) : G.square.walk x = G.walk (G.walk x) := by
  ext v
  simp only [walk, square, squareMove, avg, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← sum_div, div_div]

omit [Fintype V] [Fintype D] in
theorem zigzag_walk (x : V × D → ℝ) :
    (G.zigzag H).walk x = H.block (G.swap (H.block x)) := by
  ext z
  simp only [walk, zigzag, cross, block, swap, avg, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← sum_div, div_div]

variable [Nonempty D] [Nonempty B]

theorem preserve (x : V → ℝ) : ∑ i, G.walk x i = ∑ i, x i := by
  have h := G.walk_adj (fun _ => 1) x
  have e (v : V) : G.walk (fun _ => 1) v = 1 := by simp [walk,avg,count_pos.ne']
  simpa [dot,e] using h

theorem square_contracts {a : ℝ} (ha : Contracts G.walk a) :
    Contracts G.square.walk (a^2) := by
  intro x hx
  rw [square_walk]
  have e := ha (G.walk x) ((G.preserve x).trans hx)
  exact e.trans (by rw [sq (a^2), mul_assoc]; exact mul_le_mul_of_nonneg_left (ha x hx) (sq_nonneg _))

def means (x : V × D → ℝ) (i : V) := avg (fun j => x (i,j))
def flat (x : V × D → ℝ) (z : V × D) := means x z.1

omit [Nonempty D] in
theorem means_zero (x : V × D → ℝ) (hx : ∑ i, x i = 0) : ∑ i, means x i = 0 := by
  rw [Fintype.sum_prod_type] at hx
  simp only [means, avg, ← sum_div, hx, zero_div]

theorem flat_test {a : ℝ} (ha : Contracts G.walk a) (hn : 0 ≤ a)
    (x : V × D → ℝ) (hx : ∑ i, x i = 0) :
    |dot (flat x) (G.swap (flat x))| ≤ a * size (flat x) := by
  have e : dot (flat x) (G.swap (flat x)) =
      dot (means x) (G.walk (means x)) * Fintype.card D := by
    simp only [dot,flat,swap,Fintype.sum_prod_type,walk,sum_mul,mul_assoc,avg_total,mul_sum]
  have s : size (flat x) = size (means x) * Fintype.card D := by
    simp [size,flat,Fintype.sum_prod_type,mul_sum,mul_comm]
  have h := contract_dot hn ha (means x) _ (means_zero x hx)
  rw [mul_assoc, Real.mul_self_sqrt (size_nn _)] at h
  rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card D:ℝ)),s,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem block_flat (x : V × D → ℝ) : dot (H.block x) (flat x) = size (flat x) := by
  simp only [dot,flat,block,size,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, H.preserve,sum_const,card_univ,nsmul_eq_mul]
  unfold means
  rw [← avg_total (fun j => x (i,j))]
  ring

theorem block_energy {b : ℝ} (hb : Contracts H.walk b) (x : V × D → ℝ) :
    size (H.block x) ≤ b^2*size x + (1-b^2)*size (flat x) := by
  simp only [size,Fintype.sum_prod_type]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let f := fun j => x (i,j)
  have h := hb _ (total_center f)
  have eq : H.walk (center f) = center (H.walk f) := by
    ext j
    conv_rhs => unfold center
    rw [show avg (H.walk f) = avg f by simp [avg,preserve]]
    simp [walk,center,avg,sum_sub_distrib,sub_div, mul_div_cancel_left₀ _ count_pos.ne']
  rw [eq,center_size,center_size,show avg (H.walk f) = avg f by simp [avg,preserve]] at h
  change size (H.walk f) ≤ b^2 * size f + (1-b^2) * ∑ _ : D, avg f^2
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith

end Rotation
end ExpandersDiscrepancyAndTucker.Walk
