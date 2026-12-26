import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV6.LocalSextic

/-- The dyadic carry gives no odd powers below degree seven. -/
theorem unit_square {R : Type} [CommRing R] (p u x y z : R)
    (two : (2 : R) = p^6*u) (bx : x^2 = x) (byy : y^2 = y) (bz : z^2 = z) :
    (1 + p*x + p^2*y + p^3*z)^2 =
      (1 + p^2*x + p^4*y + p^6*z) + p^7*(u*(x + p*y + p^2*(z+x*y) + p^3*x*z + p^4*y*z)) := by
  calc
    _ = (1 + p^2*x^2 + p^4*y^2 + p^6*z^2) +
        2*p*(x + p*y + p^2*(z+x*y) + p^3*x*z + p^4*y*z) := by ring
    _ = _ := by rw [bx, byy, bz, two]; ring

/-- In the unit group modulo the seventh power the order divides 64. -/
theorem sixth_inverse {G : Type} [CommMonoid G] (v : G) (ord : v^64 = 1) :
    v^2 * (v^21)^6 = 1 := by
  rw [← pow_mul, ← pow_add, show 2+21*6 = 64*2 by decide, pow_mul, ord, one_pow]

/-- Lift the normalized equation by six more places. -/
theorem normalize {R : Type} [CommRing R] (p v s u z : R)
    (two : (2 : R) = p^6*u) (relation : p^6 = 2*s) (lift : s*v^6 = 1+p^7*z) :
    (p*v)^6 = 2 + p^13*(u*z) := by
  calc
    _ = 2*(s*v^6) := by rw [mul_pow, relation, mul_assoc]
    _ = 2 + 2*p^7*z := by rw [lift]; ring
    _ = _ := by rw [two]; ring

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

theorem sextic_depth (e f b t : Nat) (degree : e*f = 6) (even : e % 2 = 0)
    (depth : t+b = 2*e) (odd : b % 2 = 1) (shallow : b ≤ e) :
    (e = 2 ∧ f = 3 ∧ b = 1 ∧ t = 3) ∨
    (e = 6 ∧ f = 1 ∧ (b = 1 ∨ b = 3 ∨ b = 5) ∧ 7 ≤ t) := by
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at degree
    contradiction
  have he : e ≤ 6 := by
    calc
      e = e*1 := (mul_one _).symm
      _ ≤ e*f := Nat.mul_le_mul_left _ (by omega)
      _ = 6 := degree
  have pos : e ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at degree
    contradiction
  rcases (show e = 2 ∨ e = 4 ∨ e = 6 by omega) with rfl | rfl | rfl <;> omega

/-- Assembly for one dyadic place. The odd valuation and deep unit
criteria, the two point tables and endpoint comparison enter separately. -/
theorem sextic_minimum (two : (1 : K)+1 = 0) (P : Boundary K E F I)
    (e f b t mu : Nat) (degree : e*f = 6) (oddVal : Prop)
    (ram : e % 2 = 1 → oddVal) (depth : ¬oddVal → t+b = 2*e ∧ b % 2 = 1)
    (valuation : oddVal → ∃ i, P.nullity i = 0)
    (deep : ¬oddVal → e < b → ∃ i, P.nullity i = 0)
    (geometry : ¬oddVal → b ≤ e → Shallow P)
    (residueThree : e = 2 → f = 3 → b = 1 → t = 3 →
      P.a ∈ Submodule.span K (common P))
    (U : Submodule K E) (layer : 7 ≤ t → P.a ∈ U)
    (residueOne : e = 6 → f = 1 → (b = 1 ∨ b = 3 ∨ b = 5) →
      U ≤ Submodule.span K (common P))
    (endpoint : I → Nat) (specialize : ∀ i, endpoint i ≤ P.nullity i)
    (restore : ∀ i, mu ≤ endpoint i) : mu = 0 := by
  have strict : ∃ i, P.nullity i = 0 := by
    by_cases hv : oddVal
    · exact valuation hv
    by_cases hd : e < b
    · exact deep hv hd
    have sh := Nat.le_of_not_gt hd
    have even : e % 2 = 0 := by
      have h1 : e % 2 ≠ 1 := fun h => hv (ram h)
      omega
    apply shallow_choice two P (geometry hv sh)
    rcases sextic_depth e f b t degree even (depth hv).1 (depth hv).2 sh with
      ⟨h2,h3,h1,ht⟩ | ⟨h6,h1,hb,ht⟩
    · exact residueThree h2 h3 h1 ht
    · exact residueOne h6 h1 hb (layer ht)
  obtain ⟨i,hi⟩ := strict
  have lim := (restore i).trans (specialize i)
  omega

theorem table_sizes :
    2^13 = 8192 ∧ 32*128 = 4096 ∧
    8*8 + 2*216 + 120 + 64 + 32 + 2*16 = 744 ∧
    744*2*7 = 10416 ∧ 744*2*(2+4+8) = 20832 := by decide +kernel

end NumberFieldTwoTorsionV6.LocalSextic
