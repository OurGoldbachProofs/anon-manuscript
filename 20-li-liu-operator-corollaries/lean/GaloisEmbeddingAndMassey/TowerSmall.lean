import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Tower


open Multiplicative

theorem one_generator {G : Type} [Group G] [Group.FG G] (h : Group.rank G = 1) : IsCyclic G := by
  obtain ⟨S,hS,hg⟩ := Group.rank_spec G
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (hS.trans h)
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,top_unique ?_⟩
  rw [← hg, Subgroup.closure_le]
  simp

theorem two_generators {G : Type} [Group G] [Group.FG G] (x y : G)
    (gen : ∀ H : Subgroup G, x ∈ H → y ∈ H → H = ⊤) : Group.rank G ≤ 2 := by
  classical
  let S : Finset G := {x,y}
  have e : Subgroup.closure (S : Set G) = ⊤ :=
    gen _ (Subgroup.subset_closure (by simp [S])) (Subgroup.subset_closure (by simp [S]))
  exact (Group.rank_le e).trans (by simpa using Finset.card_insert_le x {y})

theorem nonabelian_rank {G : Type} [Group G] [Group.FG G] (x y : G) (ne : x*y ≠ y*x)
    (gen : ∀ H : Subgroup G, x ∈ H → y ∈ H → H = ⊤) : Group.rank G = 2 := by
  have : Nontrivial G := ⟨_,_,ne⟩
  have hp := Group.rank_pos G
  have hm := two_generators x y gen
  by_contra! h
  have : IsCyclic G := one_generator (by omega)
  let _ := IsCyclic.commGroup (α := G)
  exact ne (mul_comm _ _)

open DihedralGroup in
theorem dihedral : Fintype.card (DihedralGroup 4) = 8 ∧ Group.rank (DihedralGroup 4) = 2 := by
  refine ⟨card, nonabelian_rank (r 1) (sr 0) (by decide) ?_⟩
  intro H hx hy
  have hr (i : ZMod 4) : r i ∈ H := by
    simpa [r_one_pow] using H.pow_mem hx i.val
  refine top_unique ?_
  rintro (i|i) _
  · exact hr i
  · simpa using H.mul_mem hy (hr i)

open QuaternionGroup in
theorem quaternion : Fintype.card (QuaternionGroup 2) = 8 ∧ Group.rank (QuaternionGroup 2) = 2 := by
  refine ⟨card, nonabelian_rank (a 1) (xa 0) (by decide) ?_⟩
  intro H hx hy
  have hr (i : ZMod (2*2)) : a i ∈ H := by
    simpa [a_one_pow] using H.pow_mem hx i.val
  refine top_unique ?_
  rintro (i|i) _
  · exact hr i
  · simpa using H.mul_mem hy (hr i)

theorem elementary (p : ℕ) [Fact p.Prime] :
    Nat.card (Multiplicative (ZMod p × ZMod p)) = p^2 ∧
    Group.rank (Multiplicative (ZMod p × ZMod p)) = 2 := by
  have hc : Nat.card (Multiplicative (ZMod p × ZMod p)) = p^2 := by
    rw [← Nat.card_congr (@ofAdd (ZMod p × ZMod p))]
    simp [Nat.card_eq_fintype_card, ZMod.card, sq]
  refine ⟨hc,le_antisymm ?_ ?_⟩
  · apply two_generators (ofAdd (1,0)) (ofAdd (0,1))
    intro H hx hy
    refine top_unique ?_
    intro z _
    obtain ⟨⟨a,b⟩,rfl⟩ := ofAdd.surjective z
    have h := H.mul_mem (H.pow_mem hx a.val) (H.pow_mem hy b.val)
    simpa [← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul] using h
  · have hp := (Fact.out : p.Prime).one_lt
    have he (x : Multiplicative (ZMod p × ZMod p)) : x ^ p = 1 := by
      obtain ⟨⟨a,b⟩,rfl⟩ := ofAdd.surjective x
      simp [← ofAdd_nsmul, nsmul_eq_mul]
    have hd := card_dvd_exponent_pow_rank' _ he
    rw [hc] at hd
    exact (pow_le_pow_iff_right₀ hp).mp (Nat.le_of_dvd (pow_pos (by omega) _) hd)

structure Tri (p : ℕ) where
  a : ZMod p
  b : ZMod p
  z : ZMod p

variable {p : ℕ}

instance triMul : Mul (Tri p) := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.z+y.z+x.a*y.b⟩⟩

instance triOne : One (Tri p) := ⟨⟨0,0,0⟩⟩

instance triInv : Inv (Tri p) := ⟨fun x => ⟨-x.a,-x.b,-x.z+x.a*x.b⟩⟩

theorem mul_entries (x y : Tri p) :
    x*y = ⟨x.a+y.a,x.b+y.b,x.z+y.z+x.a*y.b⟩ := rfl

theorem inv_entries (x : Tri p) : x⁻¹ = ⟨-x.a,-x.b,-x.z+x.a*x.b⟩ := rfl

theorem one_entries : (1 : Tri p) = ⟨0,0,0⟩ := rfl

instance triGroup : Group (Tri p) where
  one_mul x := by simp [mul_entries, one_entries]
  mul_one x := by simp [mul_entries, one_entries]
  inv_mul_cancel x := by simp [mul_entries, one_entries, inv_entries]
  mul_assoc x y z := by simp [mul_entries, add_assoc, add_mul, mul_add]; ring

def triEquiv : Tri p ≃ (ZMod p × ZMod p × ZMod p) where
  toFun x := (x.a,x.b,x.z)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance triFinite [NeZero p] : Finite (Tri p) := Finite.of_equiv _ triEquiv.symm

theorem tri_pow (a b c : ZMod p) (h : a*b = 0) (n : ℕ) :
    (⟨a,b,c⟩ : Tri p)^n = ⟨n*a,n*b,n*c⟩ := by
  induction n with
  | zero => rw [pow_zero]; simp; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    change (⟨_,_,n*c+c+n*a*b⟩ : Tri p) = _
    simp [mul_assoc, h, add_mul]

theorem heisenberg (p : ℕ) [Fact p.Prime] : Nat.card (Tri p) = p^3 ∧ Group.rank (Tri p) = 2 := by
  constructor
  · rw [Nat.card_congr triEquiv]
    simp [Nat.card_eq_fintype_card, ZMod.card]
    ring
  · apply nonabelian_rank (⟨1,0,0⟩ : Tri p) ⟨0,1,0⟩
    · intro he
      have he' : (0:ZMod p)+0+1*1 = 0+0+0*0 := congrArg Tri.z he
      simp at he'
    intro H hx hy
    have hz : (⟨0,0,1⟩ : Tri p) ∈ H := by
      have h := H.mul_mem (H.mul_mem hx hy) (H.inv_mem (H.mul_mem hy hx))
      have e : (⟨1,0,0⟩ : Tri p) * ⟨0,1,0⟩ * ((⟨0,1,0⟩ : Tri p) * ⟨1,0,0⟩)⁻¹ =
          ⟨0,0,1⟩ := by simp [mul_entries, inv_entries]
      rwa [e] at h
    refine top_unique ?_
    rintro ⟨a,b,c⟩ _
    have h := H.mul_mem (H.mul_mem (H.pow_mem hy b.val) (H.pow_mem hx a.val)) (H.pow_mem hz c.val)
    rw [tri_pow _ _ _ (by simp), tri_pow _ _ _ (by simp), tri_pow _ _ _ (by simp)] at h
    simpa [mul_entries] using h

end GaloisEmbeddingAndMassey.Tower
