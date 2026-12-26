import Mathlib.Data.ZMod.Basic
import NumberFieldTwoTorsionV6.SplitGeometry
import NumberFieldTwoTorsionV6.SplitReal
import Mathlib.LinearAlgebra.Dimension.Constructions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV6.RankTwo

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem product_intersection (P Q R S : Submodule K X) :
    Module.finrank K (P.prod Q ⊓ R.prod S : Submodule K (X × X)) =
      Module.finrank K (P ⊓ R : Submodule K X) +
      Module.finrank K (Q ⊓ S : Submodule K X) := by
  rw [Submodule.prod_inf_prod, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- Products in one fixed pair of coordinates. Distinct entries can
share one factor, or have zero intersection. -/
theorem grid (P Q R S : Submodule K X)
    (dp : Module.finrank K P = 2) (dq : Module.finrank K Q = 2)
    (a : P = R ∨ P ⊓ R = ⊥) (b : Q = S ∨ Q ⊓ S = ⊥)
    (neq : P.prod Q ≠ R.prod S) :
    Module.finrank K (P.prod Q ⊓ R.prod S : Submodule K (X × X)) = 0 ∨
    Module.finrank K (P.prod Q ⊓ R.prod S : Submodule K (X × X)) = 2 := by
  simp only [product_intersection]
  rcases a with rfl | ha <;> rcases b with rfl | hb
  · exact False.elim (neq rfl)
  · right; rw [inf_idem, hb, finrank_bot, dp, add_zero]
  · right; rw [inf_idem, ha, finrank_bot, dq, zero_add]
  · left; rw [ha, hb, finrank_bot, add_zero]

/-- A plane meeting three pairwise transverse test planes meets
each in a line. -/
theorem simple_meet (P A B : Submodule K X)
    (dp : Module.finrank K P = 2) (ab : A ⊓ B = ⊥)
    (ha : 1 ≤ Module.finrank K (P ⊓ A : Submodule K X))
    (hb : 1 ≤ Module.finrank K (P ⊓ B : Submodule K X)) :
    Module.finrank K (P ⊓ A : Submodule K X) = 1 := by
  have h := SplitGeometry.two_columns P A B
  rw [dp, ab, finrank_bot] at h
  omega

omit [FiniteDimensional K X] in
/-- Simultaneous transverse projections are tested on a shared list
of incidence conditions. A separate lift is allowed for each chart. -/
theorem chart_witness {I J Z : Type} (T : I → Submodule K X)
    (Y : Z → Submodule K X) (C : J → Submodule K X) (need : I → Nat)
    (allowed : Z → Prop)
    (lift : ∀ j, ∃ z, allowed z ∧ Disjoint (Y z) (C j))
    (hit : ∀ z, allowed z → ∀ i, need i ≤ Module.finrank K (T i ⊓ Y z : Submodule K X)) :
    ∀ j, ∃ z, Disjoint (Y z) (C j) ∧
      ∀ i, need i ≤ Module.finrank K (T i ⊓ Y z : Submodule K X) := by
  intro j
  obtain ⟨z,hz,hc⟩ := lift j
  exact ⟨z,hc,hit z hz⟩

theorem two_colours {I D : Type} (character : I → D) (colour : I → Bool)
    (cross : ∀ i j, character i ≠ character j → colour i ≠ colour j)
    (a b : I) (diff : character a ≠ character b) (c : I) :
    character c = character a ∨ character c = character b := by
  by_contra! h
  have p := cross a b diff
  have q := cross c a h.1
  have r := cross c b h.2
  cases e : colour a <;> cases f : colour b <;> cases g : colour c <;>
    simp_all

/-- Scalar support is forced by the injective two-column projection
of the strict solution for each dual basis vector. -/
theorem scalar_support {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (S : Submodule (ZMod 2) V) (a b : V)
    (det : ∀ v : V, v = a ∨ v = b → ∀ f : V →ₗ[ZMod 2] ZMod 2,
      f v ≠ 0 → ∃ x ∈ S, f x ≠ 0)
    (separate : ∀ v ∉ S, ∃ f : V →ₗ[ZMod 2] ZMod 2, f v ≠ 0 ∧ S ≤ LinearMap.ker f) :
    a ∈ S ∧ b ∈ S := by
  have aux : ∀ v : V, v = a ∨ v = b → v ∈ S := by
    intro v hv
    by_contra h
    obtain ⟨f,hf,hs⟩ := separate v h
    obtain ⟨x,hx,hn⟩ := det v hv f hf
    exact hn (hs hx)
  exact ⟨aux a (.inl rfl), aux b (.inr rfl)⟩

/-- In the exceptional pair of ruling planes isotropy makes the
two images dependent. An invertible output excludes this pair. -/
theorem exceptional {K : Type} [Field K] (a b c d : K)
    (charTwo : (1 : K) + 1 = 0)
    (orth : a*d+b*c=0) (invertible : a*d-b*c ≠ 0) : False := by
  apply invertible
  have hz : b*c+b*c=0 := by
    simpa [add_mul] using congrArg (fun x : K => x*(b*c)) charTwo
  calc
    a*d-b*c = a*d+b*c-(b*c+b*c) := by ring
    _ = 0 := by rw [orth,hz,sub_zero]

/-- The only surviving active character at three thin labels is
the low bit. Neither of the two exceptional kernels kills it. -/
def limits : List Nat :=
  [779020143,795862639,1323789935,1340501871,1869053479,1869575727,1870032719,1870554951,
   2610895805,2635964379,2669649881,2678005689,3114241951,3181349787,3650068383,3683491741]

def thin (m : Nat) : Nat :=
  ((List.range 8).filter fun i => SplitReal.count 4 (m >>> (4*i)) ≤ 2).length

theorem thin_limits : ∀ m ∈ limits, 3 ≤ thin m := by decide +kernel

theorem exclude (b k : Nat) (lim : b ∈ limits) (idx : k=3 ∨ k=5)
    (active : 3 ≤ thin b → k &&& 1 = 0) : False := by
  have h := active (thin_limits b lim)
  rcases idx with rfl | rfl <;> contradiction

theorem real_triples {E : Type} (M : E → Nat)
    (cover : ∀ x y z, M x &&& M y &&& M z = 0 →
      ∃ b k : Nat, b ∈ limits ∧ (k = 3 ∨ k = 5) ∧ (3 ≤ thin b → k &&& 1 = 0)) :
    ∀ x y z, M x &&& M y &&& M z ≠ 0 := by
  intro x y z h
  obtain ⟨b,k,hb,hk,hc⟩ := cover x y z h
  exact exclude b k hb hk hc

theorem quartets :
    (0xaaeefa00 : Nat) &&& 0xafbbaa &&& 0xaf00aaee &&& 0xbbaa00fa = 0 ∧
    (0xeb00aabb : Nat) &&& 0xaabbbe00 &&& 0x7fdf5f &&& 0xeeaa00be = 0 := by
  decide +kernel

end NumberFieldTwoTorsionV6.RankTwo
