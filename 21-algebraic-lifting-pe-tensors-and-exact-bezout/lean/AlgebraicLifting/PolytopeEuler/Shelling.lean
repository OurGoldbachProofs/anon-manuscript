import AlgebraicLifting.PolytopeEuler.HVector

/-! The roof vertices give a shelling. Opposite perturbations of the vertical
functional interchange the open and closed boundary rows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar
namespace Star

variable {d : ℕ}
variable {s a t : Finset (Fin d → ℝ)} {o : (Fin d → ℝ)}


open Polynomial
variable {B : TopFan s o} {x : V d} {q r : U d}

structure Direction (B : TopFan s o) (q : U d) : Prop where
  trans : B.transverse q
  down : B.downward q
  center : ∀ x ∈ B.roof, 0 < q (B.dualRow x (some none))

theorem Direction.subset (g : Direction B q) (hx : x ∈ B.roof) : B.negative q x ⊆ outer B x := by
  intro i hi
  obtain ⟨ha,hq⟩ := (B.negative_iff _ _ _).mp hi
  exact mem_outer.mpr ⟨fun e => ((B.mem_roof _).mp hx).2 (e ▸ ha),
    fun e => (g.center _ hx).not_gt (e ▸ hq),ha⟩

def block (B : TopFan s o) (q : U d) (x : V d) :=
  interval (B.negative q x) (outer B x)

theorem Direction.cover (g : Direction B q) : patches B = B.roof.biUnion (block B q) := by
  ext T
  rw [mem_patches,mem_biUnion]
  constructor
  · rintro ⟨x,hx,hs⟩
    have hn : none ∉ T := fun h => (mem_outer.mp (hs h)).1 rfl
    obtain ⟨y,hy,h₁,h₂⟩ := Cap.maximize g.down T hn ⟨x,((B.mem_roof _).mp hx).1.1,
      fun _ hi => (mem_outer.mp (hs hi)).2.2⟩
    exact ⟨y,hy,(mem_interval (g.subset hy)).mpr ⟨h₂,fun i hi => mem_outer.mpr
      ⟨(mem_outer.mp (hs hi)).1,(mem_outer.mp (hs hi)).2.1,h₁ i hi⟩⟩⟩
  rintro ⟨x,hx,h⟩
  exact ⟨x,hx,((mem_interval (g.subset hx)).mp h).2⟩

theorem Direction.disjoint (g : Direction B q) :
    (B.roof : Set (V d)).PairwiseDisjoint (block B q) := by
  intro x hx y hy hne
  apply Finset.disjoint_left.mpr
  intro T h₁ h₂
  obtain ⟨h₁,h₁'⟩ := (mem_interval (g.subset hx)).mp h₁
  obtain ⟨h₂,h₂'⟩ := (mem_interval (g.subset hy)).mp h₂
  have hxy := Cap.lower_vertex g.trans hx ((B.mem_roof _).mp hy).1.1
    (fun _ h => (mem_outer.mp (h₂' (h₁ h))).2.2) hne.symm
  exact hxy.not_gt (Cap.lower_vertex g.trans hy ((B.mem_roof _).mp hx).1.1
    (fun _ h => (mem_outer.mp (h₁' (h₂ h))).2.2) hne)

theorem shell_polynomial (c : Context s o) (g : Direction B q) :
    hPoly s = ∑ x ∈ B.roof, X ^ (B.negative q x).card := by
  rw [hPoly,c.patch_sum B (hTerm (dim s)),g.cover,sum_biUnion g.disjoint,
    dim_full ⟨_,c.hi⟩,finrank_pi,Fintype.card_fin]
  refine sum_congr rfl fun x hx => ?_
  have he := interval_sum (g.subset hx)
  rw [c.outer_card hx] at he
  exact he

theorem shell_coeff (c : Context s o) (g : Direction B q) (k : ℕ) :
    h s k = (B.layer q k).card := by
  rw [h,shell_polynomial c g,finsetSum_coeff,Cap.layer,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [coeff_X_pow]
  by_cases he : (B.negative q x).card = k
  · rw [ite_eq_left he.symm,ite_eq_left he,Nat.cast_one]
  rw [ite_eq_right (Ne.symm he),ite_eq_right he,Nat.cast_zero]

theorem bound_dual (B : TopFan s o) (u : U d) : ∃ m : ℝ,
    ∀ x ∈ (B.D.K B.h).extremePoints ℝ, ∀ i, |u (B.dualRow x i)| < m := by
  let G := (B.D.K B.h).extremePoints ℝ
  let _ : Finite G := (polytope B.mem).1
  let f : (↥G × Row s) → ℝ := fun z => |u (B.dualRow z.1.val z.2)|
  obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
  refine ⟨m+1,fun x hx i => lt_of_le_of_lt ?_ (lt_add_one m)⟩
  exact hm (Set.mem_range_self (f := f) (⟨x,hx⟩,i))

def shifted (B : TopFan s o) (u : U d) (m : ℝ) : U d := m • B.D.L (some none) + u

theorem shifted_apply (B : TopFan s o) (u : U d) (m : ℝ) (x : V d) :
    shifted B u m x = m * B.D.L (some none) x + u x := rfl

theorem vertical (B : TopFan s o) (x : V d) :
    B.D.L (some none) x = - B.D.L none x := by
  rw [B.row_none,neg_neg,B.row_some]
  exact Cap.normal_self _ _

theorem shifted_outer (c : Context s o) (u : U d) (m : ℝ)
    (hx : x ∈ B.roof) {i : Row s} (hi : i ∈ outer B x) :
    shifted B u m (B.dualRow x i) = u (B.dualRow x i) := by
  rw [shifted_apply,B.dual_delta ((B.mem_roof _).mp hx).1 (c.roof_center hx),
    ite_eq_right (mem_outer.mp hi).2.1.symm,mul_zero,zero_add]

theorem shifted_direction (c : Context s o) (u : U d) (m : ℝ) (hu : B.transverse u)
    (hb : ∀ x ∈ (B.D.K B.h).extremePoints ℝ, ∀ i, |u (B.dualRow x i)| < m) :
    Direction B (shifted B u m) := by
  have hp (x) (hx : x ∈ B.roof) : 0 < shifted B u m (B.dualRow x (some none)) := by
    have hx' := ((B.mem_roof _).mp hx).1
    have he := (abs_lt.mp (hb x hx' (some none))).1
    rw [shifted_apply,B.dual_delta hx' (c.roof_center hx),ite_eq_left rfl,mul_one]
    linarith only [he]
  refine ⟨?_,?_,hp⟩
  · intro x hx i hi
    by_cases e : i = some none
    · rw [e]
      exact (hp x hx).ne'
    have hi' : i ∈ outer B x :=
      mem_outer.mpr ⟨fun h => ((B.mem_roof _).mp hx).2 (h ▸ hi),e,hi⟩
    rw [shifted_outer c u m hx hi']
    exact hu _ hx _ hi
  intro x hx hi
  have he := (abs_lt.mp (hb x hx none)).2
  rw [shifted_apply,vertical,B.dual_delta hx (show none ∈ active B.D.L B.h x from hi),
    ite_eq_left rfl,mul_neg,mul_one]
  linarith only [he]

theorem directions_of (c : Context s o) (hu : B.transverse q) :
    ∃ m, Direction B (shifted B q m) ∧ Direction B (shifted B (-q) m) ∧
      ∀ x ∈ B.roof, B.negative (shifted B (-q) m) x =
        outer B x \ B.negative (shifted B q m) x := by
  obtain ⟨m,hm⟩ := bound_dual B q
  have hr := shifted_direction (B := B) c (-q) m
    (fun x hx i hi => neg_ne_zero.mpr (hu x hx i hi))
    (fun x hx i => by rw [LinearMap.neg_apply,abs_neg]; exact hm _ hx i)
  refine ⟨m,shifted_direction c _ _ hu hm,hr,fun x hx => ?_⟩
  ext i
  rw [Finset.mem_sdiff (s := outer B x) (t := B.negative (shifted B q m) x)]
  by_cases hi : i ∈ outer B x
  · have ha := (mem_outer.mp hi).2.2
    have hn := hu x hx i ha
    rw [B.negative_iff,B.negative_iff,shifted_outer c _ _ hx hi,shifted_outer c _ _ hx hi,
      LinearMap.neg_apply,neg_lt_zero,and_iff_right ha,and_iff_right hi,and_iff_right ha,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h hn.symm⟩
  exact iff_of_false (fun h => hi (hr.subset hx h)) (fun h => hi h.1)

theorem directions (c : Context s o) (B : TopFan s o) :
    ∃ q r, Direction B q ∧ Direction B r ∧
      ∀ x ∈ B.roof, B.negative r x = outer B x \ B.negative q x := by
  obtain ⟨p,_,_,ht,_⟩ := B.generic_tilt B.centre_mem
  obtain ⟨m,hq,hr,he⟩ := directions_of c ht
  exact ⟨_,_,hq,hr,he⟩

end Star
end AlgebraicLifting.PolytopeEuler
