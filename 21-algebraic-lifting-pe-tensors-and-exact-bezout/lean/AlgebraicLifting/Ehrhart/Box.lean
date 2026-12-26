import AlgebraicLifting.Ehrhart.Frame

/-! Quotient and remainder in the lattice cone.  Reflection in the center
of the fundamental box exchanges all the open and closed ends. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

variable {β ι : Type} [Fintype β] [Fintype ι] (F : Frame β ι) {v : β → ℝ}

omit [Fintype ι] in
theorem Frame.box_nonneg (x : F.Box v) : 0 ≤ x.val.1 := by
  have h : (0 : ℝ) ≤ (x.val.1 : ℝ) := calc
    0 ≤ ∑ i, F.coord (castGrid x.val) i := sum_nonneg fun i _ => (x.property i).1.1
    _ = _ := F.height _
  exact_mod_cast h

theorem Frame.box_bound (hp : ∃ i, 0 < v i) (x : F.Box v) :
    x.val.1 ≤ (Fintype.card ι : ℤ) := by
  obtain ⟨i,hi⟩ := hp
  have h : ∑ j, F.coord (castGrid x.val) j < ∑ _ : β, (1 : ℝ) :=
    sum_lt_sum (fun j _ => sub_nonneg.mp (x.property j).2.1) ⟨i,mem_univ _,(x.property i).lt hi⟩
  rw [F.height,sum_const,card_univ,nsmul_eq_mul,mul_one,F.size] at h
  have h' : (x.val.1 : ℝ) < ((Fintype.card ι + 1 : ℕ) : ℝ) := h
  have : x.val.1 < ((Fintype.card ι + 1 : ℕ) : ℤ) := by exact_mod_cast h'
  omega

def Frame.reflect (x : F.Box v) : F.Box (-v) :=
  ⟨F.shift (fun _ => 1) - x.val,by
    intro i
    rw [map_sub,map_sub,F.shift_coord,Pi.sub_apply,Pi.neg_apply,Nat.cast_one]
    exact ⟨(x.property i).2,by rw [neg_neg,sub_sub_cancel]; exact (x.property i).1⟩⟩

def Frame.opposite (v : β → ℝ) : F.Box v ≃ F.Box (-v) where
  toFun := F.reflect
  invFun x := ⟨F.shift (fun _ => 1) - x.val,by
    intro i
    rw [map_sub,map_sub,F.shift_coord,Pi.sub_apply,Nat.cast_one]
    have h := x.property i
    rw [Pi.neg_apply] at h
    exact ⟨by rw [← neg_neg (v i)]; exact h.2,by rw [sub_sub_cancel]; exact h.1⟩⟩
  left_inv x := Subtype.ext (sub_sub_cancel _ _)
  right_inv x := Subtype.ext (sub_sub_cancel _ _)

theorem Frame.opposite_height (x : F.Box v) :
    (F.opposite v x).val.1 = (Fintype.card ι : ℤ) + 1 - x.val.1 := by
  change (∑ _ : β, ((1 : ℕ) : ℤ)) - x.val.1 = _
  simp [F.size]

def Frame.Slice (v : β → ℝ) (t : ℕ) :=
  {x : Grid ι // x.1 = (t : ℤ) ∧ ∀ i, side (v i) (F.coord (castGrid x) i)}

def Parts (β : Type) [Fintype β] (k : ℤ) :=
  {n : β → ℕ // (∑ i, (n i : ℤ)) = k}

omit [Fintype ι] in
theorem Frame.split (hv : ∀ i, v i ≠ 0) (t : ℕ) :
    Nonempty ((Σ y : F.Box v, Parts β ((t : ℤ) - y.val.1)) ≃ F.Slice v t) := by
  let f : (Σ y : F.Box v, Parts β ((t : ℤ) - y.val.1)) → F.Slice v t := fun ⟨y,n⟩ =>
    ⟨y.val + F.shift n.val,by
      change y.val.1 + ∑ i, (n.val i : ℤ) = t
      rw [n.property,add_sub_cancel]
    ,by
      intro i
      rw [map_add,map_add,F.shift_coord,Pi.add_apply]
      have hy := (y.property i).1
      exact ⟨add_nonneg hy.1 (Nat.cast_nonneg _),fun h => hy.2
        (le_antisymm (by linarith [Nat.cast_nonneg (α := ℝ) (n.val i)]) hy.1)⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨y,n⟩ ⟨z,m⟩ he
    have he' : y.val + F.shift n.val = z.val + F.shift m.val := congrArg Subtype.val he
    have hnm : n.val = m.val := by
      funext i
      have h := congrArg (fun x => F.coord (castGrid x) i) he'
      simp only [map_add,F.shift_coord,Pi.add_apply] at h
      exact (y.property i).unique (z.property i) h
    have hyz : y = z := Subtype.ext (add_right_cancel (by rw [hnm] at he'; exact he'))
    subst z
    rw [show n = m from Subtype.ext hnm]
  rintro ⟨x,ht,hx⟩
  choose n hn using fun i => window.peel (hv i) (hx i)
  let y : F.Box v := ⟨x - F.shift n,fun i => by
    rw [map_sub,map_sub,F.shift_coord,Pi.sub_apply]
    exact hn i⟩
  have h : ∑ i, (n i : ℤ) = t - y.val.1 := by
    change ∑ i, (n i : ℤ) = t - (x.1 - ∑ i, (n i : ℤ))
    rw [ht,sub_sub_cancel]
  exact ⟨⟨y,⟨n,h⟩⟩,Subtype.ext (sub_add_cancel _ _)⟩

end AlgebraicLifting.Ehrhart
