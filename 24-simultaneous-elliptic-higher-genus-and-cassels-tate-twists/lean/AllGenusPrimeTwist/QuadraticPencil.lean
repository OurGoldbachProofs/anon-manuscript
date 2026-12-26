import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Full graph pencils and the obstruction to endpoint replacement. -/
namespace AllGenusPrimeTwist.Pencil
open Matrix
variable {K ι : Type} [Field K]

def change [DecidableEq ι] (N : Matrix ι ι K) (z : K) := z • (1 : Matrix ι ι K) + z ^ 2 • N

theorem shape [DecidableEq ι] (N : Matrix ι ι K) (z : K) :
    change N z = z • (1 + z • N) := by
  rw [change, smul_add, smul_smul, sq]

theorem nilpotent [Fintype ι] [DecidableEq ι] [CharP K 2] (N : Matrix ι ι K) (hN : N*N = 0) (z : K) :
    (1 + z • N) * (1 + z • N) = 1 := by
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, hN,
      smul_zero, smul_zero, add_zero, add_assoc]
  have hz : z • N + z • N = 0 := by ext; exact CharTwo.add_self_eq_zero _
  rw [hz,add_zero]

theorem inverse_product [Fintype ι] [DecidableEq ι] [CharP K 2] (N : Matrix ι ι K) (hN : N*N = 0) (z : K) :
    change N z * (1 + z • N) = z • (1 : Matrix ι ι K) := by
  rw [shape, smul_mul_assoc, nilpotent N hN]

theorem normal_coordinates [Fintype ι] [DecidableEq ι] [CharP K 2] (N : Matrix ι ι K) (hN : N*N = 0) (z : K) :
    1 + (1 + N) * change N z = (1+z) • (1 + z • N) := by
  rw [change, add_mul,one_mul,mul_add,mul_smul_comm,mul_one,mul_smul_comm,hN,
      smul_zero,add_zero,add_smul,one_smul,smul_add,smul_smul,sq]
  abel

theorem two_planes [Fintype ι] [DecidableEq ι] (J N : Matrix ι ι K) (hJ : J.IsSymm) (h : (J*N).IsSymm) (z : K) :
    (J * change N z).IsSymm := by
  rw [change, mul_add, mul_smul_comm, mul_one, mul_smul_comm]
  exact (hJ.smul _).add (h.smul _)

theorem disjoint [Fintype ι] [DecidableEq ι] [CharP K 2] (N : Matrix ι ι K) (hN : N*N = 0)
    {z w : K} (h : z ≠ w) (v : ι → K) (hv : change N z *ᵥ v = change N w *ᵥ v) :
    v = 0 := by
  have hzw : z+w ≠ 0 := mt CharTwo.add_eq_zero.mp h
  have hsum : change N (z+w) = change N z + change N w := by
    rw [change,change,change,CharTwo.add_sq,add_smul,add_smul]
    abel
  have left : (1+(z+w) • N) * change N (z+w) = (z+w) • (1 : Matrix ι ι K) := by
    rw [shape,mul_smul_comm,nilpotent N hN]
  have he : change N (z+w) *ᵥ v = 0 := by
    rw [hsum,add_mulVec,hv]
    ext i
    exact CharTwo.add_self_eq_zero _
  have hx := congrArg ((1+(z+w) • N : Matrix ι ι K).mulVec) he
  rw [mulVec_mulVec,left,smul_mulVec,one_mulVec,mulVec_zero] at hx
  exact (smul_eq_zero.mp hx).resolve_left hzw

/-- A coordinate Lagrangian, defined already over the prime field. -/
def mixed (S : Set ι) (x y : ι → K) : Prop :=
  (∀ i, i ∉ S → x i = 0) ∧ ∀ i ∈ S, y i = 0

theorem orthogonal [Fintype ι] {S : Set ι} {x y u v : ι → K}
    (hx : mixed S x y) (hu : mixed S u v) :
    dotProduct x v + dotProduct u y = 0 := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i ∈ S
  · simp [hx.2 i h,hu.2 i h]
  simp [hx.1 i h,hu.1 i h]

theorem hits_both [DecidableEq ι] (S : Set ι) (a b : ι) (ha : a ∈ S) (hb : b ∉ S) :
    (∃ x : ι → K, x ≠ 0 ∧ mixed S x 0) ∧ (∃ y : ι → K, y ≠ 0 ∧ mixed S 0 y) := by
  constructor
  · refine ⟨Pi.single a 1, by simp, fun i hi => ?_, by simp⟩
    exact Pi.single_eq_of_ne (show i ≠ a from fun h => hi (h.symm ▸ ha)) _
  · refine ⟨Pi.single b 1, by simp, by simp, fun i hi => ?_⟩
    exact Pi.single_eq_of_ne (show i ≠ b from fun h => hb (h ▸ hi)) _

theorem obstruction [Fintype ι] [DecidableEq ι] (T : Matrix ι ι K) (hs : T.IsSymm) (hn : T ≠ 0)
    (hc : 2 < Fintype.card ι) :
    ∃ S : Set ι, (∃ a, a ∈ S) ∧ (∃ b, b ∉ S) ∧
      ∀ x, mixed S x (T *ᵥ x) → x = 0 := by
  have third (i j : ι) : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have le : (Finset.univ : Finset ι) ⊆ {i,j} := by
      intro a _
      by_cases ha : a = i
      · simp [ha]
      simp [h a ha]
    have hi := Finset.card_le_card le
    have hj := Finset.card_insert_le i ({j} : Finset ι)
    simp only [Finset.card_univ,Finset.card_singleton] at hi hj
    omega
  by_cases d : ∃ i, T i i ≠ 0
  · obtain ⟨i,hi⟩ := d
    obtain ⟨k,hk,_⟩ := third i i
    refine ⟨{i},⟨i,rfl⟩,⟨k,hk⟩,fun x hx => ?_⟩
    have he := hx.2 i rfl
    rw [mulVec,dotProduct, Finset.sum_eq_single i] at he
    · ext j
      by_cases h : j = i
      · subst j; exact (mul_eq_zero.mp he).resolve_left hi
      exact hx.1 j h
    · exact fun j _ h => by rw [hx.1 j h,mul_zero]
    · simp
  push Not at d
  have ne : ∃ i j, T i j ≠ 0 := by
    by_contra! h
    exact hn (by ext i j; exact h i j)
  obtain ⟨i,j,hij⟩ := ne
  obtain ⟨k,hki,hkj⟩ := third i j
  refine ⟨{i,j},⟨i,by simp⟩,⟨k,by simp [hki,hkj]⟩,fun x hx => ?_⟩
  have aux (a b : ι) (ha : a ∈ ({i,j} : Set ι)) (hb : T a b ≠ 0)
      (he : ∀ l ∈ ({i,j} : Set ι), l ≠ b → l = a) : x b = 0 := by
    have hw := hx.2 a ha
    rw [mulVec,dotProduct,Finset.sum_eq_single b] at hw
    · exact (mul_eq_zero.mp hw).resolve_left hb
    · intro l _ hl
      by_cases H : l ∈ ({i,j} : Set ι)
      · rw [he l H hl,d,zero_mul]
      rw [hx.1 l H,mul_zero]
    · simp
  have hji : T j i ≠ 0 := by rw [show T j i = T i j from hs.apply i j]; exact hij
  ext l
  by_cases hl : l ∈ ({i,j} : Set ι)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact aux j _ (by simp) hji (by simp)
    exact aux i _ (by simp) hij (by simp)
  exact hx.1 l hl

end AllGenusPrimeTwist.Pencil
