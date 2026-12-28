import ErdosHajnalBlockadesAndSixVertexSystems.EhbBProduct
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- A scale-uniform pure pair condition on the given host. -/
def LinearPairs (G : SimpleGraph V) (R : ℕ) : Prop :=
  ∀ (S : Finset V) (q : ℕ), 0 < q → R*q ≤ S.card →
    ∃ A ⊆ S, ∃ B ⊆ S, q ≤ A.card ∧ q ≤ B.card ∧ (FullCross G A B ∨ FullCross Gᶜ A B)

theorem product_pure_join {G : SimpleGraph V} {A B S : Finset V} {a b : ℕ}
    (ha : A ⊆ S) (hb : B ⊆ S) (ca : ProductAtLeast G A a) (cb : ProductAtLeast G B b)
    (hc : FullCross Gᶜ A B) : ProductAtLeast G S (a+b) := by
  obtain ⟨X,hx,Y,hy,c,i,m⟩ := ca
  obtain ⟨X',hx',Y',hy',c',i',m'⟩ := cb
  exact product_add (hx.trans ha) (hx'.trans hb) (hy.trans ha) (hy'.trans hb)
    c c' i i' (fun _ u _ v => hc _ (hy u) _ (hy' v)) m m'

theorem product_pure_add {G : SimpleGraph V} {A B S : Finset V} {a b : ℕ}
    (ha : A ⊆ S) (hb : B ⊆ S) (ca : ProductAtLeast G A a) (cb : ProductAtLeast G B b)
    (hc : FullCross G A B ∨ FullCross Gᶜ A B) : ProductAtLeast G S (a+b) := by
  rcases hc with h|h
  · exact product_compl.mp (product_pure_join ha hb (product_compl.mpr ca) (product_compl.mpr cb)
      (by rwa [compl_compl]))
  · exact product_pure_join ha hb ca cb h

theorem linear_pair_product {G : SimpleGraph V} {R k : ℕ} (h : LinearPairs G R)
    (hr : 0 < R) {S : Finset V} (hs : R^k ≤ S.card) :
    ProductAtLeast G S (2^k) := by
  induction k generalizing S with
  | zero =>
    rw [pow_zero] at hs ⊢
    exact product_one G hs
  | succ k ih =>
    rw [pow_succ'] at hs
    obtain ⟨A,ha,B,hb,ca,cb,cross⟩ := h S _ (Nat.pow_pos hr) hs
    rw [pow_succ,mul_two]
    exact product_pure_add ha hb (ih ca) (ih cb) cross

/-- Replacing the scale factor R by the next power of two permits a simple
power-law estimate with no lower-order exception. -/
theorem linear_pair_power [Fintype V] {G : SimpleGraph V} {R b : ℕ}
    (h : LinearPairs G R) (hr : 0 < R) (hb : R ≤ 2^b) :
    Fintype.card V ≤ homNum G ^ (3*b) := by
  by_cases hn : Fintype.card V ≤ 1
  · exact small_order_power G hn _
  have ht : 2 ≤ homNum G := homNum_two G (lt_of_not_ge hn)
  have ex : ∃ m : ℕ, homNum G ^ 2 < 2 ^ m := ⟨_,Nat.lt_two_pow_self⟩
  have h' := Nat.find_spec ex
  have hz : Nat.find ex ≠ 0 := by
    intro e
    rw [e,pow_zero] at h'
    have hp := Nat.pow_pos (n := 2) (by omega : 0 < homNum G)
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hm] at h'
  have hl := le_of_not_gt (Nat.find_min ex (show m < Nat.find ex by omega))
  have hu : Fintype.card V < R^(m+1) := by
    by_contra! he
    exact h'.not_ge (product_to_hom (linear_pair_product h hr (k := m+1)
      (S := Finset.univ) (by rwa [Finset.card_univ])))
  calc
    _ ≤ R^(m+1) := hu.le
    _ ≤ (2^b)^(m+1) := Nat.pow_le_pow_left hb _
    _ = (2^(m+1))^b := by rw [← pow_mul, mul_comm,pow_mul]
    _ ≤ (homNum G ^ 3)^b := by
      apply Nat.pow_le_pow_left
      rw [pow_succ,show (3:ℕ) = 2+1 from rfl,pow_succ (homNum G)]
      exact Nat.mul_le_mul hl ht
    _ = _ := (pow_mul _ _ _).symm

theorem linear_pair_eh [Fintype V] {G : SimpleGraph V} {R b : ℕ}
    (h : LinearPairs G R) (hr : 0 < R) (hb : R ≤ 2^b) (hp : 0 < b) :
    ∃ T : Finset V, Homogeneous G T ∧
      (Fintype.card V : ℝ) ^ ((3*b : ℕ) : ℝ)⁻¹ ≤ T.card := by
  obtain ⟨T,ht,hT⟩ := homNum_attained G
  exact ⟨T,ht,by rw [hT]; exact (reciprocal_iff_order (by omega)).mpr (linear_pair_power h hr hb)⟩

end Ehb
