import AlgebraicLifting.Ehrhart.Shells

/-! A translated height lattice handles all congruence classes of a rational
dilation at once.  The shift changes sign under reflection. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open Polynomial
variable {β ι : Type} [Fintype β] [Fintype ι]
namespace Frame

variable (F : Frame β ι) {v : β → ℝ} {δ : ℝ}

def ShiftBox (v : β → ℝ) (δ : ℝ) :=
  {x : Grid ι // ∀ i, window (v i) (F.coord (castGrid x + (δ,0)) i)}

def ShiftSlice (v : β → ℝ) (δ : ℝ) (k : ℤ) :=
  {x : Grid ι // x.1 = k ∧ ∀ i, side (v i) (F.coord (castGrid x + (δ,0)) i)}

instance shiftBoxFinite (v : β → ℝ) (δ : ℝ) : Finite (F.ShiftBox v δ) := by
  let K := Set.Icc (0 : β → ℝ) (fun _ => 1)
  have hc : IsCompact K := isCompact_Icc
  have he : IsClosedEmbedding (fun x : Grid ι => castGrid x + (δ,0)) :=
    (Homeomorph.addRight _).isClosedEmbedding.comp castGrid_closed
  have hc' := he.isCompact_preimage
    (hc.image F.coord.symm.toLinearMap.continuous_of_finiteDimensional)
  apply (Set.finite_coe_iff (s := {x : Grid ι |
    ∀ i, window (v i) (F.coord (castGrid x + (δ,0)) i)})).mpr
  apply hc'.finite_of_discrete.subset
  intro x hx
  refine ⟨F.coord (castGrid x + (δ,0)),⟨fun i => (hx i).1.1,?_⟩,F.coord.symm_apply_apply _⟩
  intro i
  exact sub_nonneg.mp (hx i).2.1

instance shiftBoxFintype (v : β → ℝ) (δ : ℝ) : Fintype (F.ShiftBox v δ) := Fintype.ofFinite _

omit [Fintype ι] in
theorem complement_window (x : Grid ι) (δ : ℝ) (i : β) :
    F.coord (castGrid (F.shift (fun _ => 1) - x) + (-δ,0)) i =
      1 - F.coord (castGrid x + (δ,0)) i := by
  rw [map_sub,show ((-δ,0) : Space ι) = - (δ,0) by simp,← sub_eq_add_neg,
    sub_sub, map_sub,F.shift_coord,Pi.sub_apply,Nat.cast_one]

def reverseShift (v : β → ℝ) (δ : ℝ) : F.ShiftBox v δ ≃ F.ShiftBox (-v) (-δ) where
  toFun y := ⟨F.shift (fun _ => 1) - y.val,by
    intro i
    rw [F.complement_window,Pi.neg_apply]
    exact ⟨(y.property i).2,by rw [neg_neg,sub_sub_cancel]; exact (y.property i).1⟩⟩
  invFun y := ⟨F.shift (fun _ => 1) - y.val,by
    intro i
    have e := F.complement_window y.val (-δ) i
    rw [neg_neg] at e
    rw [e]
    have h := y.property i
    rw [Pi.neg_apply] at h
    exact ⟨by rw [← neg_neg (v i)]; exact h.2,by rw [sub_sub_cancel]; exact h.1⟩⟩
  left_inv x := Subtype.ext (sub_sub_cancel _ _)
  right_inv x := Subtype.ext (sub_sub_cancel _ _)

theorem reverseShift_height (y : F.ShiftBox v δ) :
    (F.reverseShift v δ y).val.1 = (Fintype.card ι : ℤ) + 1 - y.val.1 := by
  change (∑ _ : β, ((1 : ℕ) : ℤ)) - y.val.1 = _
  simp [F.size]

omit [Fintype ι] in
theorem translated_split (hv : ∀ i, v i ≠ 0) (δ : ℝ) (k : ℤ) :
    Nonempty ((Σ y : F.ShiftBox v δ, Parts β (k - y.val.1)) ≃ F.ShiftSlice v δ k) := by
  let f : (Σ y : F.ShiftBox v δ, Parts β (k - y.val.1)) → F.ShiftSlice v δ k := fun ⟨y,n⟩ =>
    ⟨y.val + F.shift n.val,by
      change y.val.1 + ∑ i, (n.val i : ℤ) = k
      rw [n.property,add_sub_cancel]
    ,by
      intro i
      rw [map_add castGrid,add_right_comm,map_add,F.shift_coord,Pi.add_apply]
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
      apply (y.property i).unique (z.property i)
      simp only [map_add,Pi.add_apply]
      linarith
    have hyz : y = z := Subtype.ext (add_right_cancel (by rw [hnm] at he'; exact he'))
    subst z
    rw [show n = m from Subtype.ext hnm]
  rintro ⟨x,ht,hx⟩
  choose n hn using fun i => window.peel (hv i) (hx i)
  let y : F.ShiftBox v δ := ⟨x - F.shift n,fun i => by
    rw [map_sub,sub_add_eq_add_sub,map_sub,F.shift_coord,Pi.sub_apply]
    exact hn i⟩
  have h : ∑ i, (n i : ℤ) = k - y.val.1 := by
    change ∑ i, (n i : ℤ) = k - (x.1 - ∑ i, (n i : ℤ))
    rw [ht,sub_sub_cancel]
  exact ⟨⟨y,⟨n,h⟩⟩,Subtype.ext (sub_add_cancel _ _)⟩

theorem shift_bound (y : F.ShiftBox v δ) {k : ℤ} (hk : 0 ≤ k + δ)
    (hp : 0 < k + δ ∨ ∃ i, 0 < v i) :
    y.val.1 ≤ k + Fintype.card ι := by
  let u := F.coord (castGrid y.val + (δ,0))
  have hu : ∑ i, u i = (y.val.1 : ℝ) + δ := F.height _
  have hl (i : β) : u i ≤ 1 := sub_nonneg.mp (y.property i).2.1
  have hh : (∑ i, u i) < (∑ _ : β, (1 : ℝ)) + (k + δ) := by
    rcases hp with hp|⟨i,hi⟩
    · exact (sum_le_sum (fun i _ => hl i)).trans_lt (lt_add_of_pos_right _ hp)
    exact (sum_lt_sum (fun i _ => hl i) ⟨i,mem_univ _,(y.property i).lt hi⟩).trans_le
      (le_add_of_nonneg_right hk)
  rw [hu,sum_const,card_univ,nsmul_eq_mul,mul_one,F.size,Nat.cast_add,Nat.cast_one] at hh
  have h : (y.val.1 : ℝ) < k + (Fintype.card ι : ℝ) + 1 := by linarith
  have : y.val.1 < k + Fintype.card ι + 1 := by exact_mod_cast h
  omega

def periodicPiece (v : β → ℝ) (δ : ℝ) : ℝ[X] :=
  ∑ y : F.ShiftBox v δ, shell (Fintype.card ι) y.val.1

theorem piece_degree (v : β → ℝ) (δ : ℝ) : (F.periodicPiece v δ).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => shell_degree _ _

theorem piece_eval (hv : ∀ i, v i ≠ 0) {k : ℤ} (hk : 0 ≤ k + δ)
    (hp : 0 < k + δ ∨ ∃ i, 0 < v i) :
    (F.periodicPiece v δ).eval (k : ℝ) = Nat.card (F.ShiftSlice v δ k) := by
  rw [periodicPiece,eval_finsetSum,← Nat.card_congr (F.translated_split hv δ k).some,
    Nat.card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  have hy := F.shift_bound y hk hp
  rw [parts_card F.size (by omega),Nat.cast_choose_eq_descPochhammer_div,shell,eval_mul,
    eval_comp,eval_add,eval_X,eval_C,eval_C,div_eq_mul_inv]
  rw [show ((k - y.val.1 + Fintype.card ι).toNat : ℝ) =
      (k : ℝ) + (Fintype.card ι-y.val.1) by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring]

theorem piece_neg (hv : ∀ i, v i ≠ 0) {k : ℤ} (hk : k + δ < 0) :
    (F.periodicPiece v δ).eval (k : ℝ) =
      (-1 : ℝ)^Fintype.card ι * Nat.card (F.ShiftSlice (-v) (-δ) (-k)) := by
  have hn : (0 : ℝ) < ↑(-k) + -δ := by rw [Int.cast_neg]; linarith
  rw [← F.piece_eval (v := -v) (fun i => neg_ne_zero.mpr (hv i)) hn.le (.inl hn),
    periodicPiece,periodicPiece,eval_finsetSum,eval_finsetSum,mul_sum]
  apply Fintype.sum_equiv (F.reverseShift v δ)
  intro y
  rw [F.reverseShift_height,← shell_reflect,Int.cast_neg,neg_neg]
end Frame

end AlgebraicLifting.Ehrhart
