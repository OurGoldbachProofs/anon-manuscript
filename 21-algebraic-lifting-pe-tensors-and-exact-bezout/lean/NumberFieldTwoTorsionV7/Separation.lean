import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV7.Separation

structure Test (K : Type) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type} [Field K]

def Test.det (m : Test K) : K := m.a*m.d - m.b*m.c

def Test.diff (m n : Test K) : Test K :=
  ⟨m.a-n.a, m.b-n.b, m.c-n.c, m.d-n.d⟩

def Test.kills (m : Test K) (x y : K) : Prop :=
  m.a*x + m.b*y = 0 ∧ m.c*x + m.d*y = 0

theorem singular (m : Test K) (x y : K) (nz : x ≠ 0 ∨ y ≠ 0) (hit : m.kills x y) :
    m.det = 0 := by
  rcases nz with hx | hy
  · have h : m.det*x = (m.a*x + m.b*y)*m.d - (m.c*x + m.d*y)*m.b := by
      unfold Test.det
      ring
    rw [hit.1, hit.2, zero_mul, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hx
  · have h : m.det*y = (m.c*x + m.d*y)*m.a - (m.a*x + m.b*y)*m.c := by
      unfold Test.det
      ring
    rw [hit.1, hit.2, zero_mul, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hy

/-- A nonzero row annihilating a line identifies the line as its kernel. -/
theorem line_kernel (m : Test K) (x y a b : K)
    (nz : x ≠ 0 ∨ y ≠ 0) (hit : m.kills x y) (row : a*x + b*y = 0) :
    m.kills b (-a) := by
  have first := singular ⟨m.a,m.b,a,b⟩ x y nz ⟨hit.1,row⟩
  have second := singular ⟨m.c,m.d,a,b⟩ x y nz ⟨hit.2,row⟩
  constructor
  · simpa only [Test.det, mul_neg, sub_eq_add_neg] using first
  · simpa only [Test.det, mul_neg, sub_eq_add_neg] using second

/-- One torsion test is imposed at each label. For two labels of
opposite character the difference test is invertible. -/
theorem separated_row (m n : Test K) (x y s t a b : K)
    (sep : (m.diff n).det ≠ 0)
    (nz : x ≠ 0 ∨ y ≠ 0) (nz' : s ≠ 0 ∨ t ≠ 0)
    (hit : m.kills x y) (hit' : n.kills s t)
    (row : a*x+b*y = 0) (row' : a*s+b*t = 0) : a = 0 ∧ b = 0 := by
  have u := line_kernel m x y a b nz hit row
  have v := line_kernel n s t a b nz' hit' row'
  have d : (m.diff n).kills b (-a) := by
    unfold Test.kills Test.diff
    constructor
    · change (m.a-n.a)*b+(m.b-n.b)*(-a) = 0
      rw [sub_mul, sub_mul, sub_add_sub_comm, u.1, v.1, sub_self]
    · change (m.c-n.c)*b+(m.d-n.d)*(-a) = 0
      rw [sub_mul, sub_mul, sub_add_sub_comm, u.2, v.2, sub_self]
  by_contra both
  have ne : b ≠ 0 ∨ -a ≠ 0 := by
    by_cases hb : b = 0
    · exact Or.inr (neg_ne_zero.mpr (fun ha => both ⟨ha,hb⟩))
    · exact Or.inl hb
  exact sep (singular _ _ _ ne d)

/-- Torsion pairings on the two scalar columns of the idle plane. -/
def idleTest (x w z : K) : Test K := ⟨x+z, x, x+w, x+z⟩

theorem idle_nonzero (two : (1 : K)+1 = 0) (x w : K) :
    (idleTest x w 0).det ≠ 0 ∨ (idleTest x w 1).det ≠ 0 := by
  have h : (idleTest x w 1).det - (idleTest x w 0).det = 1 := by
    calc
      _ = (1+1)*x + 1 := by unfold Test.det idleTest; ring
      _ = _ := by rw [two, zero_mul, zero_add]
  by_cases hz : (idleTest x w 0).det = 0
  · rw [hz, sub_zero] at h
    right; rw [h]; exact one_ne_zero
  · exact Or.inl hz

variable {E F I : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- E is the scalar square-class space after extension of scalars.
Only binary point witnesses are inserted in sample. output evaluates
one scalar against both strict columns on a fixed basis of the plane. -/
structure Boundary (K E F I : Type) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] where
  a : E
  output : E →ₗ[K] F
  tor : I → Test K
  bit : I → Bool
  sample : I → Set (E × E)
  pair : E × E → K × K
  nullity : I → Nat
  hit : ∀ i, nullity i ≠ 0 → ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ (tor i).kills x y ∧
    ∀ z ∈ sample i, (pair z).1*x + (pair z).2*y = 0
  split : ∀ i z, z ∈ sample i → (pair z).1 = 0 → (pair z).2 = 0 →
    output z.1 = 0 ∧ output z.2 = 0

def common (P : Boundary K E F I) : Set E :=
  {v | ∃ i j, ∃ z : E × E, P.bit i ≠ P.bit j ∧ z ∈ P.sample i ∧
      z ∈ P.sample j ∧ (v = z.1 ∨ v = z.2)}

structure Shallow (P : Boundary K E F I) : Prop where
  separated : ∀ i j, P.bit i ≠ P.bit j → ((P.tor i).diff (P.tor j)).det ≠ 0
  idle : P.output P.a = 0 → ∃ (x w : K) (i j : I),
    P.tor i = idleTest x w 0 ∧ P.tor j = idleTest x w 1

theorem common_annihilator (P : Boundary K E F I) (h : Shallow P)
    (bad : ∀ i, P.nullity i ≠ 0) :
    Submodule.span K (common P) ≤ LinearMap.ker P.output := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,j,z,ne,zi,zj,cv⟩
  obtain ⟨x,y,nz,hit,row⟩ := P.hit i (bad i)
  obtain ⟨s,t,nz',hit',row'⟩ := P.hit j (bad j)
  have p := separated_row _ _ x y s t (P.pair z).1 (P.pair z).2
    (h.separated i j ne) nz nz' hit hit' (row z zi) (row' z zj)
  have k := P.split i z zi p.1 p.2
  apply LinearMap.mem_ker.mpr
  rcases cv with rfl | rfl
  · exact k.1
  · exact k.2

theorem shallow_choice (two : (1 : K)+1 = 0) (P : Boundary K E F I)
    (h : Shallow P) (sp : P.a ∈ Submodule.span K (common P)) :
    ∃ i, P.nullity i = 0 := by
  by_contra! bad
  have zero := LinearMap.mem_ker.mp (common_annihilator P h bad sp)
  obtain ⟨x,w,i,j,lo,hi⟩ := h.idle zero
  have det (k : I) : (P.tor k).det = 0 := by
    obtain ⟨u,v,nz,hit,_⟩ := P.hit k (bad k)
    exact singular _ u v nz hit
  rcases idle_nonzero two x w with low | high
  · exact low (lo ▸ det i)
  · exact high (hi ▸ det j)

end NumberFieldTwoTorsionV7.Separation
