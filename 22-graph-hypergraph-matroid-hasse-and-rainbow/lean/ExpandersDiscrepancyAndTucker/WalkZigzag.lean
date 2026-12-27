module
public import ExpandersDiscrepancyAndTucker.WalkResolvent

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Walk

variable {V : Type} [Fintype V]

namespace Rotation
variable {D B : Type} [Fintype D] [Fintype B] [Nonempty D] [Nonempty B]
variable (G : Rotation V D) (H : Rotation D B)

theorem norm_upgrade {a c : ℝ} {A : (V → ℝ) → V → ℝ} (h : Contracts A a)
    (ha : 0 ≤ a) (hc : a ≤ c) : Contracts A c := by
  intro x hx
  exact (h x hx).trans (mul_le_mul_of_nonneg_right (by gcongr) (size_nn _))

omit [Nonempty D] in
theorem norm_of_quad {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ x, (∑ i, x i) = 0 →
      |dot x ((G.zigzag H).walk x)| ≤ r*size x) :
    Contracts (G.zigzag H).walk r := by
  let K := G.zigzag H
  intro x hx
  have f (y z : V × D → ℝ) (hy : ∑ i, y i = 0) (hz : ∑ i, z i = 0) :
      2 * dot y (K.walk z) ≤ r * (size y + size z) := by
    apply polar K.walk_adj
    · exact bound _ (by simp [sum_add_distrib,hy,hz])
    · exact bound _ (by simp [sum_sub_distrib,hy,hz])
  have p : ∑ i, K.walk x i = 0 := (K.preserve x).trans hx
  rcases hr.eq_or_lt with he|hp
  · have e := f (K.walk x) x p hx
    rw [self,← he,zero_mul] at e
    change size (K.walk x) ≤ _
    rw [← he]
    linarith
  exact norm_from_pair K.walk_adj hp x
    (f _ _ (by rw [← mul_sum,hx,mul_zero]) p)

theorem zigzag_root {a b r : ℝ} (ha : Contracts G.walk a) (hb : Contracts H.walk b)
    (an : 0 ≤ a) (bn : 0 ≤ b) (hr : b^2 ≤ r) (ar : a ≤ r)
    (poly : (1-b^2)*a*r + b^2 ≤ r^2) : Contracts (G.zigzag H).walk r := by
  apply G.norm_of_quad H ((sq_nonneg b).trans hr)
  intro x hx
  rw [zigzag_walk,H.block_adj, show dot (G.swap (H.block x)) (H.block x) =
    dot (H.block x) (G.swap (H.block x)) by simp [dot,mul_comm]]
  have f := G.flat_test ha an x hx
  have e := H.block_energy hb x
  have d := H.block_flat x
  rcases bn.eq_or_lt with he|hp
  · have z : size (H.block x - flat x) ≤ 0 := by
      have eq : size (H.block x - flat x) = size (H.block x) + size (flat x) -
          2 * dot (H.block x) (flat x) := by
        simp only [size,dot,Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [eq,d]
      rw [← he] at e
      linarith
    have w : H.block x = flat x := by
      ext i
      have v : (H.block x i - flat x i)^2 ≤ 0 :=
        (single_le_sum (f := fun j => (H.block x j - flat x j)^2)
          (fun j _ => sq_nonneg _) (mem_univ i)).trans z
      nlinarith
    have le : size (flat x) ≤ size x := by
      have g := H.block_energy (norm_upgrade hb bn (show b ≤ 1 by linarith)) x
      rw [w] at g
      linarith
    rw [w]
    exact f.trans (mul_le_mul ar le (size_nn _) (an.trans ar))
  have q := G.signed_estimate an hp (abs_of_nonneg (sq_nonneg b)) hr poly _ _ d f _ e
  have q' := G.signed_estimate an hp ((abs_neg (b^2)).trans (abs_of_nonneg (sq_nonneg b)))
    hr poly _ _ d f _ e
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith
  · exact le_of_mul_le_mul_left q (sq_pos_of_pos hp)

theorem rvw {a b : ℝ} (ha : Contracts G.walk a) (hb : Contracts H.walk b)
    (an : 0 ≤ a) (bn : 0 ≤ b) : Contracts (G.zigzag H).walk (a+b+b^2) := by
  apply G.zigzag_root H ha hb an bn (by linarith) (by nlinarith)
  have p : 0 ≤ a+b+b^2 := by positivity
  nlinarith [mul_nonneg (show 0 ≤ b^2*a by positivity) p, mul_nonneg bn p]

def bound (a b : ℝ) : ℝ :=
  ((1-b^2)*a + Real.sqrt (((1-b^2)*a)^2 + 4*b^2))/2

theorem sharper {a b : ℝ} (ha : Contracts G.walk a) (hb : Contracts H.walk b)
    (an : 0 ≤ a) (bn : 0 ≤ b) (au : a < 1) (bu : b < 1) :
    Contracts (G.zigzag H).walk (bound a b) ∧ bound a b < 1 := by
  let p := (1-b^2)*a
  let s := Real.sqrt (p^2 + 4*b^2)
  have b2 : b^2 < 1 := by nlinarith
  have pn : 0 ≤ p := mul_nonneg (by linarith) an
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have se : s^2 = p^2 + 4*b^2 := Real.sq_sqrt (by positivity)
  have eq : bound a b = (p+s)/2 := rfl
  have pr : p < 1-b^2 := by unfold p; nlinarith
  have br : b^2 ≤ bound a b := by rw [eq]; nlinarith
  have ar : a ≤ bound a b := by
    rw [eq]
    have c : 0 ≤ (1-a^2)*b^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    have d : (2*a-p)^2 ≤ s^2 := by rw [se]; unfold p; linarith
    nlinarith
  refine ⟨G.zigzag_root H ha hb an bn br ar ?_, ?_⟩
  · rw [eq]
    change p * _ + _ ≤ _
    linarith
  · rw [eq]; nlinarith



abbrev Ports (B : Type) := (B × B) × (B × B)

theorem iterate_step (F : Rotation V (B × B)) (K : Rotation (Ports B) B)
    (hf : Contracts F.walk (1/2)) (hk : Contracts K.walk (1/5)) :
    Contracts (F.square.zigzag K).walk (1/2) :=
  norm_upgrade (F.square.rvw K (F.square_contracts hf) hk (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

noncomputable def towers (B : Type) : ℕ → Type
  | 0 => Ports B
  | n+1 => towers B n × Ports B

instance finiteTowers (B : Type) [Fintype B] (n : ℕ) : Fintype (towers B n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Ports B))
  | succ n ih => exact inferInstanceAs (Fintype (towers B n × Ports B))

noncomputable def family (K : Rotation (Ports B) B) : (n : ℕ) → Rotation (towers B n) (B × B)
  | 0 => K.square
  | n+1 => ((family K n).square.zigzag K)

theorem expander_family (K : Rotation (Ports B) B) (hk : Contracts K.walk (1/5)) (n : ℕ) :
    Contracts (family K n).walk (1/2) ∧
    Fintype.card (towers B n) = (Fintype.card B ^ 4)^(n+1) ∧
    Fintype.card (B × B) = Fintype.card B ^ 2 := by
  refine ⟨?_, ?_, by rw [Fintype.card_prod,sq]⟩
  · induction n with
    | zero => exact norm_upgrade (K.square_contracts hk) (by norm_num) (by norm_num)
    | succ n ih => exact iterate_step _ K ih hk
  · have h : Fintype.card (Ports B) = Fintype.card B ^ 4 := by
      simp only [Ports,Fintype.card_prod]; ring
    induction n with
    | zero => rw [pow_one]; exact h
    | succ n ih =>
      change Fintype.card (towers B n × Ports B) = _
      rw [Fintype.card_prod,ih,h,pow_succ _ (n+1)]

end Rotation
end ExpandersDiscrepancyAndTucker.Walk
