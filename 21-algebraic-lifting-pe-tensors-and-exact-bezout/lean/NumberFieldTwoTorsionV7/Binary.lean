import NumberFieldTwoTorsionV7.Depth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV7.Binary
open Separation Paired Depth

variable {K E F I k : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [Field k]

/-- In the quotient of length four, division by the square (1+π)^2
leaves the coefficient 1+c at depth three. -/
theorem cubic {R : Type} [CommRing R] (π c : R) (sq : π^2 = 2) (z : π^4 = 0) :
    (1+π)^2 * (1+π^3*(1+c)) = 1-π^2*(1+π*c) := by
  have h : (1+π)^2 * (1+π^3*(1+c)) - (1-π^2*(1+π*c)) =
      (2-π^2)*(π+π^2+π^3*(1+c)) + π^4*(1+π*(1+c)+(2+π)*(1+c)) := by ring
  apply sub_eq_zero.mp
  rw [h,z,zero_mul,sub_eq_zero.mpr sq.symm,zero_mul,zero_add]

/-- At every zero-bit label, a shared infinity point detects the
same kernel. The two near-root points give a diagonal constraint. -/
structure RootRows (P : Boundary K E F I) (D : Test K) (U : Set E) : Prop where
  nonbinary : ¬ D.kills 1 1
  atZero : ∀ i, P.bit i = false → ∃ j z, (P.tor i).diff (P.tor j) = D ∧
    z ∈ P.sample i ∧ z ∈ P.sample j ∧ P.a - z.2 ∈ U
  near : ∃ i j z w, P.bit i = false ∧ P.bit j = false ∧
    z ∈ P.sample i ∧ w ∈ P.sample j ∧
    (P.pair z).1 - (P.pair w).1 = 1 ∧ (P.pair z).2 - (P.pair w).2 = 1

theorem root_elimination (P : Boundary K E F I) (D : Test K) (U : Set E)
    (two : (1 : K)+1 = 0) (bad : ∀ i, P.nullity i ≠ 0) (zero : ∀ x ∈ U, P.output x = 0)
    (rows : RootRows P D U) : P.output P.a = 0 := by
  by_contra nz
  have find : ∀ i, P.bit i = false → ∃ x y,
      (x ≠ 0 ∨ y ≠ 0) ∧ D.kills x y ∧ ∀ z ∈ P.sample i,
      (P.pair z).1*x + (P.pair z).2*y = 0 := by
    intro i hi
    obtain ⟨j,z,hd,hz,hz',mem⟩ := rows.atZero i hi
    obtain ⟨x,y,ne,hx,rx⟩ := P.hit i (bad i)
    obtain ⟨s,t,nt,hs,rs⟩ := P.hit j (bad j)
    have dx : D.kills (P.pair z).2 (-(P.pair z).1) := by
      rw [← hd]
      exact diff_kills _ _ _ _ (line_kernel _ _ _ _ _ ne hx (rx _ hz))
        (line_kernel _ _ _ _ _ nt hs (rs _ hz'))
    have det : (P.pair z).2 ≠ 0 ∨ -(P.pair z).1 ≠ 0 := by
      by_contra! nn
      have co := (P.split i z hz (neg_eq_zero.mp nn.2) nn.1).2
      have q := zero _ mem
      rw [map_sub,co,sub_zero] at q
      exact nz q
    refine ⟨_,_,det,dx,?_⟩
    intro w hw
    have u := line_kernel (⟨(P.pair w).1,(P.pair w).2,0,0⟩ : Test K) x y
      _ _ ne ⟨rx _ hw,by simp⟩ (rx _ hz)
    exact u.1
  obtain ⟨i,j,z,w,hi,hj,hz,hw,ha,hb⟩ := rows.near
  obtain ⟨x,y,nx,dx,rx⟩ := find i hi
  obtain ⟨s,t,ns,ds,rs⟩ := find j hj
  have q := line_kernel D x y _ _ nx dx (rx _ hz)
  have r := line_kernel D s t _ _ ns ds (rs _ hw)
  have sub : D.kills ((P.pair z).2-(P.pair w).2) (-((P.pair z).1-(P.pair w).1)) := by
    constructor
    · rw [neg_sub' (P.pair z).1 (P.pair w).1,mul_sub,mul_sub,sub_add_sub_comm,q.1,r.1,sub_self]
    · rw [neg_sub' (P.pair z).1 (P.pair w).1,mul_sub,mul_sub,sub_add_sub_comm,q.2,r.2,sub_self]
  rw [ha,hb,neg_eq_iff_add_eq_zero.mpr two] at sub
  exact rows.nonbinary sub

theorem opposite_columns (P : Boundary K E F I) (h : Shallow P)
    (bad : ∀ i, P.nullity i ≠ 0) (U : Set E) (zero : ∀ x ∈ U, P.output x = 0)
    (points : ∃ x y, x ∈ common P ∧ y ∈ common P ∧ P.a - (x-y) ∈ U) :
    P.output P.a = 0 := by
  obtain ⟨x,y,hx,hy,u⟩ := points
  have kill : ∀ z ∈ common P, P.output z = 0 :=
    fun _ hz => LinearMap.mem_ker.mp (common_annihilator P h bad (Submodule.subset_span hz))
  have q := zero _ u
  simpa only [map_sub,kill x hx,kill y hy,sub_zero] using q

end NumberFieldTwoTorsionV7.Binary

