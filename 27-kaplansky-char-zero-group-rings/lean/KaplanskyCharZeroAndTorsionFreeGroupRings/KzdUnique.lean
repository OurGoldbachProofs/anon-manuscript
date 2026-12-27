import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.VectorSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G R : Type*} [Group G] [Semiring R] [NoZeroDivisors R]

theorem domainUP [UniqueProds G] : NoZeroDivisors (MonoidAlgebra R G) := inferInstance

theorem leftOrderTUP [LinearOrder G] [MulLeftStrictMono G] : TwoUniqueProds G :=
  inferInstance

theorem rightOrderTUP [LinearOrder G] [MulRightStrictMono G] : TwoUniqueProds G :=
  inferInstance

theorem groupUPtoTUP [UniqueProds G] : TwoUniqueProds G :=
  UniqueProds.toTwoUniqueProds_of_group

theorem uniqueIdentity {u v : MonoidAlgebra R G} (h : u * v = 1)
    {a b : G} (ha : a ∈ u.coeff.support) (hb : b ∈ v.coeff.support)
    (e : UniqueMul u.coeff.support v.coeff.support a b) : a * b = 1 := by
  classical
  have nz := mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  rw [← MonoidAlgebra.coeff_mul_mul_of_uniqueMul e, h] at nz
  by_contra ne
  simp [MonoidAlgebra.one_def, Ne.symm ne] at nz

theorem unitBound [TwoUniqueProds G] {u v : MonoidAlgebra R G} (h : u * v = 1) :
    u.coeff.support.card * v.coeff.support.card ≤ 1 := by
  by_contra! hn
  obtain ⟨⟨a,b⟩, h₁, ⟨c,d⟩, h₂, ne, p, q⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hn
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
  have eq := q ha hb ((uniqueIdentity h ha hb p).trans (uniqueIdentity h hc hd q).symm)
  exact ne (Prod.ext eq.1 eq.2)

theorem unitTUP [Nontrivial R] [TwoUniqueProds G] {u v : MonoidAlgebra R G} (h : u * v = 1) :
    ∃ a : G, ∃ r : R, r ≠ 0 ∧ u = MonoidAlgebra.single a r := by
  classical
  have hn : u ≠ 0 ∧ v ≠ 0 := (mul_ne_zero_iff.mp (h ▸ one_ne_zero : u * v ≠ 0))
  obtain ⟨hu,hv⟩ := hn
  have hn : 0 < u.coeff.support.card ∧ 0 < v.coeff.support.card := by
    simp only [Finset.card_pos, Finsupp.support_nonempty_iff, ne_eq, MonoidAlgebra.coeff_eq_zero, 
    hu, hv, not_false_eq_true, and_self]
  have hb := (Nat.le_mul_of_pos_right u.coeff.support.card hn.2).trans (unitBound h)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm hb hn.1)
  refine ⟨a, u.coeff a, Finsupp.mem_support_iff.mp (by simp [ha]), ?_⟩
  ext b
  by_cases eq : a = b
  · subst b; simp
  · have hz : b ∉ u.coeff.support := by simp [ha, Ne.symm eq]
    simp [Finsupp.notMem_support_iff.mp hz, eq]

end KaplanskyCharZeroAndTorsionFreeGroupRings
