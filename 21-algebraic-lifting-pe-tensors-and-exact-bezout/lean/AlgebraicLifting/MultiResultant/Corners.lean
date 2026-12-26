import AlgebraicLifting.MultiResultant.Degree
import AlgebraicLifting.EffectiveNS.BiMacaulay

/-! Two opposite corner rectangles in the critical Macaulay degree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

namespace Bi

open MvPolynomial Finset MixedVolume EffectiveNS.Biprojective

variable {d : Degrees}

variable {i j k : Fin 3}

theorem width_order (d : Degrees) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 2) :
    width d l = d i l + d j l + d k l := by
  have h : (univ : Finset (Fin 3)) = {i,j,k} := by
    ext r
    simp [fin_three hij hik hjk r]
  rw [width,h,sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),sum_singleton,add_assoc]

def low (j k : Fin 3) (r : Rows d) : Prop :=
  r.1.val < d j 0 ∧ r.2.val < d k 1

def high (j k : Fin 3) (r : Rows d) : Prop :=
  width d 0 ≤ r.1.val + d k 0 ∧ width d 1 ≤ r.2.val + d j 1

open scoped Classical

def depth (j k : Fin 3) (r : Rows d) : ℕ :=
  if low j k r then width d 0 - r.1.val else if high j k r then r.1.val + 1 else 0

theorem corner_descent (hd : ∀ i l, 0 < d i l)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r s : Rows d)
    (h : low j k r ∨ high j k r)
    (hx : s.1.val = if low j k r then r.1.val + d i 0 else r.1.val - d i 0) :
    depth j k s < depth j k r := by
  have h0 := width_order d hij hik hjk 0
  have h1 := width_order d hij hik hjk 1
  have hi := hd i 0
  have hr := r.1.isLt
  unfold depth
  unfold low high at *
  split_ifs at hx ⊢ <;> omega

theorem corner_count {c : Rows d → Cols d}
    (h : ∀ r, (c r).1 = i → low j k r ∨ high j k r) :
    (∑ r, if (c r).1 = i then 1 else 0) ≤ d j 0 * d k 1 + d k 0 * d j 1 := by
  let S := {r : Rows d // (c r).1 = i}
  let f (r : S) : Grid d j k :=
    if hl : low j k r.val then .inl (⟨_,hl.1⟩,⟨_,hl.2⟩)
    else
      have hh := (h _ r.property).resolve_left hl
      .inr (⟨width d 0 - (r.val.1.val+1),by have := hh.1; have := r.val.1.isLt; omega⟩,
        ⟨width d 1 - (r.val.2.val+1),by have := hh.2; have := r.val.2.isLt; omega⟩)
  have hf : Function.Injective f := by
    intro x y he
    unfold f at he
    split_ifs at he <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.mk.injEq] at he
    · exact Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    have h0 := x.val.1.isLt
    have h1 := x.val.2.isLt
    have h2 := y.val.1.isLt
    have h3 := y.val.2.isLt
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rw [sum_boole,Nat.cast_id,← Fintype.card_subtype]
  simpa only [Grid,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

def endpoint (d : Degrees) (i j : Fin 3) (u : Index d) : ℤ :=
  if u.1 = i then (if u.2 = 0 then 1 else 0) +
    (if u.2 = (Fin.last _,Fin.last _) then 1 else 0)
  else if u.1 = j then (if u.2 = (Fin.last _,0) then 1 else 0)
  else if u.2 = (0,Fin.last _) then 1 else 0

theorem single_column (z : Cols d) (s : Rows d) (e : Slot d z.1) :
    (∑ f, if place z f = s then (if f = e then (1 : ℤ) else 0) else 0) =
      if place z e = s then 1 else 0 := by
  rw [Fintype.sum_eq_single e]
  · simp
  intro f hf
  simp [hf]

theorem column_corner (b : Fin (width d 0 - d i 0) × Fin (width d 1 - d i 1))
    (j : Fin 3) (s : Rows d) :
    macaulay (endpoint d i j) s ⟨i,b⟩ =
      (if place ⟨i,b⟩ 0 = s then 1 else 0) +
      (if place ⟨i,b⟩ (Fin.last _,Fin.last _) = s then 1 else 0) := by
  rw [macaulay,Matrix.of_apply,← single_column,← single_column,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : place ⟨i,b⟩ e = s <;> simp [endpoint,h]

theorem column_first (hij : i ≠ j) (b : Fin (width d 0 - d j 0) × Fin (width d 1 - d j 1))
    (s : Rows d) :
    macaulay (endpoint d i j) s ⟨j,b⟩ =
      if place ⟨j,b⟩ (Fin.last _,0) = s then 1 else 0 := by
  rw [macaulay,Matrix.of_apply,← single_column]
  simp [endpoint,hij.symm]

theorem column_second (hik : i ≠ k) (hjk : j ≠ k)
    (b : Fin (width d 0 - d k 0) × Fin (width d 1 - d k 1)) (s : Rows d) :
    macaulay (endpoint d i j) s ⟨k,b⟩ =
      if place ⟨k,b⟩ (0,Fin.last _) = s then 1 else 0 := by
  rw [macaulay,Matrix.of_apply,← single_column]
  simp [endpoint,hik.symm,hjk.symm]

end Bi

end AlgebraicLifting.MultiResultant
