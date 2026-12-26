import NumberFieldTwoTorsionV7.Separation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV7.Paired
open Separation

variable {K E F I : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F]

theorem diff_kills (m n : Test K) (x y : K)
    (u : m.kills x y) (v : n.kills x y) : (m.diff n).kills x y := by
  unfold Test.kills Test.diff
  constructor
  · change (m.a-n.a)*x+(m.b-n.b)*y = 0
    rw [sub_mul,sub_mul,sub_add_sub_comm,u.1,v.1,sub_self]
  · change (m.c-n.c)*x+(m.d-n.d)*y = 0
    rw [sub_mul,sub_mul,sub_add_sub_comm,u.2,v.2,sub_self]

def nonzero (D : Test K) : Prop := D.a ≠ 0 ∨ D.b ≠ 0 ∨ D.c ≠ 0 ∨ D.d ≠ 0

/-- A witness shared by a same-character pair detects a kernel line
of the torsion difference. Only one of its two columns need be detected. -/
def witness (P : Boundary K E F I) (D : Test K) (c : Bool) (v : E) : Prop :=
  ∃ i j z, P.bit i = c ∧ (P.tor i).diff (P.tor j) = D ∧
    z ∈ P.sample i ∧ z ∈ P.sample j ∧ (v = z.1 ∨ v = z.2)

theorem kernel_line (P : Boundary K E F I) (D : Test K) (c : Bool) (v : E)
    (hw : witness P D c v) (hv : P.output v ≠ 0) (bad : ∀ i, P.nullity i ≠ 0) :
    ∃ i x y, P.bit i = c ∧ (x ≠ 0 ∨ y ≠ 0) ∧ (P.tor i).kills x y ∧ D.kills x y := by
  obtain ⟨i,j,z,hi,hd,zi,zj,fac⟩ := hw
  obtain ⟨x,y,nx,kx,rx⟩ := P.hit i (bad i)
  obtain ⟨s,t,ns,ks,rs⟩ := P.hit j (bad j)
  have u := line_kernel _ _ _ _ _ nx kx (rx z zi)
  have w := line_kernel _ _ _ _ _ ns ks (rs z zj)
  have ne : (P.pair z).2 ≠ 0 ∨ -(P.pair z).1 ≠ 0 := by
    by_contra! h
    have zero := P.split i z zi (neg_eq_zero.mp h.2) h.1
    rcases fac with rfl | rfl
    · exact hv zero.1
    · exact hv zero.2
  exact ⟨i,_,_,hi,ne,u,hd ▸ diff_kills _ _ _ _ u w⟩

theorem one_side (P : Boundary K E F I) (h : Shallow P)
    (bad : ∀ i, P.nullity i ≠ 0) (D : Test K) (nz : nonzero D) :
    ∃ c, ∀ v, witness P D c v → P.output v = 0 := by
  by_contra! both
  obtain ⟨v,hv,dv⟩ := both false
  obtain ⟨w,hw,dw⟩ := both true
  obtain ⟨i,x,y,ci,nx,kx,dx⟩ := kernel_line P D false v hv dv bad
  obtain ⟨j,s,t,cj,ns,ks,ds⟩ := kernel_line P D true w hw dw bad
  have sep := h.separated i j (by rw [ci,cj]; decide)
  have r := separated_row _ _ _ _ _ _ _ _ sep nx ns kx ks dx.1 ds.1
  have u := separated_row _ _ _ _ _ _ _ _ sep nx ns kx ks dx.2 ds.2
  exact nz.elim (fun f => f r.1) (fun p => p.elim (fun f => f r.2)
    (fun q => q.elim (fun f => f u.1) (fun f => f u.2)))

/-- If the output vanishes on the next layer, only the leading coefficient
matters. A difference at level d may use two points at a smaller level. -/
def Leading (P : Boundary K E F I) (D : Test K) (c : Bool)
    (δ : E) (higher : Set E) : Prop :=
  ∃ x y, witness P D c x ∧ (y = 0 ∨ witness P D c y) ∧ δ - (x - y) ∈ higher

theorem vanishes (P : Boundary K E F I) (h : Shallow P)
    (bad : ∀ i, P.nullity i ≠ 0) (D : Test K) (nz : nonzero D)
    (δ : E) (higher : Set E) (stop : ∀ v ∈ higher, P.output v = 0)
    (rep : ∀ c, Leading P D c δ higher) : P.output δ = 0 := by
  obtain ⟨c,hc⟩ := one_side P h bad D nz
  obtain ⟨x,y,hx,hy,hs⟩ := rep c
  have v := stop _ hs
  have zy : P.output y = 0 := hy.elim (fun e => e ▸ map_zero P.output) (hc y)
  simpa only [map_sub,hc _ hx,zy,sub_zero] using v

theorem idle_choice (P : Boundary K E F I) (two : (1 : K)+1 = 0)
    (h : Shallow P) (bad : ∀ i, P.nullity i ≠ 0) (zero : P.output P.a = 0) :
    False := by
  obtain ⟨x,w,i,j,lo,hi⟩ := h.idle zero
  have det (k : I) : (P.tor k).det = 0 := by
    obtain ⟨u,v,nz,hit,_⟩ := P.hit k (bad k)
    exact singular _ u v nz hit
  rcases idle_nonzero two x w with low | high
  · exact low (lo ▸ det i)
  · exact high (hi ▸ det j)

end NumberFieldTwoTorsionV7.Paired
