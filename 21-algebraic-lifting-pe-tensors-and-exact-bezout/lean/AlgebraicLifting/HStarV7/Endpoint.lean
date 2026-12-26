import AlgebraicLifting.HStarV7.Chosen
import AlgebraicLifting.HStarV7.RefineBox

/-! Changing the sign at the unique marked vertex moves exactly the
marked integral points to the next height. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7
open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Classical

variable {β ι : Type} [Fintype β]

namespace Stellar
variable {F : Frame β ι} {u v : β → ℝ}

def fractional (x : F.Box u) := trim ∘ F.coord (castGrid x.val)

theorem fractional_inj :
    Function.Injective (fractional (F := F) (u := u)) := by
  intro x y h
  apply Subtype.ext
  apply castGrid_closed.injective
  apply F.coord.injective
  exact funext fun j => trim_inj (x.property j) (y.property j) (congrFun h j)

theorem change_box (hv : ∀ j, v j ≠ 0) (x : F.Box u) :
    ∃ y : F.Box v, fractional y = fractional x := by
  let a := F.coord (castGrid x.val)
  let n (j) := move (u j) (a j)
  let p (j) := move (v j) (a j)
  let w := x.val - F.shift n + F.shift p
  have he (j : β) : F.coord (castGrid w) j = trim (a j) + move (v j) (a j) := by
    unfold w
    rw [map_add,map_sub,map_add,map_sub,F.shift_coord,F.shift_coord,Pi.add_apply,Pi.sub_apply]
    exact congrArg (· + (p j : ℝ)) (recover (x.property j))
  have hw (j : β) : window (v j) (F.coord (castGrid w) j) ∧
      trim (F.coord (castGrid w) j) = trim (a j) := by
    rw [he]
    exact restore (x.property j) (hv j)
  exact ⟨⟨w,fun j => (hw j).1⟩,funext fun j => (hw j).2⟩

theorem change_equiv (F : Frame β ι) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) :
    ∃ f : F.Box u ≃ F.Box v, ∀ x, fractional (f x) = fractional x := by
  choose f h using fun x : F.Box u => change_box hv x
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply fractional_inj
      rw [← h x,← h y,he]
    intro y
    obtain ⟨x,hx⟩ := change_box hu y
    exact ⟨x,fractional_inj ((h x).trans hx)⟩
  exact ⟨Equiv.ofBijective f hf,h⟩

theorem single_mark (m : β → Prop) (c : β) (hm : ∀ i, m i ↔ i = c)
    (x : F.Box u) :
    admissible m (F.coord (castGrid x.val)) ↔ fractional x c = 0 := by
  rw [fractional,Function.comp_apply,trim_zero,← integral_endpoint (x.property c)]
  constructor
  · exact fun h => h c ((hm c).mpr rfl)
  intro h i hi
  rw [(hm i).mp hi]
  exact h

theorem swap_height (m : β → Prop) (c : β) (hm : ∀ i, m i ↔ i = c)
    (hu : 0 < u c) (hv : v c < 0) (hs : ∀ j, j ≠ c → (u j < 0 ↔ v j < 0))
    {x : F.Box u} {y : F.Box v} (h : fractional y = fractional x) :
    y.val.1.toNat = x.val.1.toNat + if admissible m (F.coord (castGrid x.val)) then 1 else 0 := by
  let a := F.coord (castGrid x.val)
  let b := F.coord (castGrid y.val)
  have he (j : β) : b j - move (v j) (b j) = a j - move (u j) (a j) :=
    (recover (y.property j)).trans ((congrFun h j).trans (recover (x.property j)).symm)
  have hf (j : β) : trim (b j) = trim (a j) := congrFun h j
  have he' (j : β) (hj : j ≠ c) : b j = a j := by
    have hn : move (v j) (b j) = move (u j) (a j) := by
      simp only [move,digit,hf,(hs j hj)]
    have hi := he j
    rw [hn] at hi
    linarith only [hi]
  have heq : (y.val.1 : ℝ) = (x.val.1 : ℝ) + (b c - a c) := by
    have hs' : (∑ j ∈ univ.erase c, b j) = ∑ j ∈ univ.erase c, a j :=
      sum_congr rfl fun j hj => he' j (mem_erase.mp hj).1
    change (castGrid y.val).1 = (castGrid x.val).1 + _
    rw [← F.height,← F.height]
    change (∑ j, b j) = (∑ j, a j) + _
    rw [← add_sum_erase _ b (mem_univ c),← add_sum_erase _ a (mem_univ c),hs']
    ring
  have hc := he c
  have h1 := F.box_nonneg x
  have h2 := F.box_nonneg y
  simp only [single_mark m c hm x]
  by_cases hx : fractional x c = 0
  · rw [ite_eq_left hx]
    change trim (a c) = 0 at hx
    simp only [move,digit,hf,hx,ite_true,ite_eq_left hv,ite_eq_right hu.not_gt,
      Nat.cast_one,Nat.cast_zero] at hc
    have hi : y.val.1 = x.val.1 + 1 := by
      exact_mod_cast (show (y.val.1 : ℝ) = (x.val.1 : ℝ) + 1 by linarith only [heq,hc])
    omega
  rw [ite_eq_right hx]
  change trim (a c) ≠ 0 at hx
  simp only [move,hf,ite_eq_right hx,Nat.cast_zero] at hc
  have hi : y.val.1 = x.val.1 := by
    exact_mod_cast (show (y.val.1 : ℝ) = (x.val.1 : ℝ) by linarith only [heq,hc])
  omega

end Stellar

variable [Fintype ι]

theorem endpoint_swap (F : Frame β ι) (m : β → Prop) (q r : Space ι) (c : β)
    (hm : ∀ i, m i ↔ i = c) (hq : 0 < F.coord q c) (hr : 0 < F.coord r c)
    (htq : ∀ i, F.coord q i ≠ 0) (htr : ∀ i, F.coord r i ≠ 0)
    (hs : ∀ i, i ≠ c → (0 < F.coord q i ↔ F.coord r i < 0)) :
    F.numerator (-F.coord r) = (X - 1) * chosenPoly F m q + F.numerator (F.coord q) := by
  have hv (j : β) : (-F.coord r) j ≠ 0 := neg_ne_zero.mpr (htr j)
  have hs' (j : β) (hj : j ≠ c) : F.coord q j < 0 ↔ (-F.coord r) j < 0 := by
    rw [Pi.neg_apply,neg_lt_zero]
    have hq' := htq j
    have hr' := htr j
    have hh := hs j hj
    constructor <;> intro h <;> by_contra! hn
    · exact (hh.mpr (lt_of_le_of_ne hn hr')).not_gt h
    exact h.not_gt (hh.mp (lt_of_le_of_ne hn hq'.symm))
  obtain ⟨f,hf⟩ := Stellar.change_equiv F htq hv
  let S := univ.filter fun x : F.Box (F.coord q) => admissible m (F.coord (castGrid x.val))
  have he : chosenPoly F m q = ∑ x ∈ S, (X : ℝ[X]) ^ x.val.1.toNat :=
    (sum_subtype (p := fun x : F.Box (F.coord q) => admissible m (F.coord (castGrid x.val)))
      S (fun _ => by simp [S]) (fun x => (X : ℝ[X]) ^ x.val.1.toNat)).symm
  rw [he,Frame.numerator,Frame.numerator]
  unfold S
  rw [sum_filter,mul_sum,← sum_add_distrib]
  symm
  apply Fintype.sum_equiv f
  intro x
  rw [Stellar.swap_height m c hm hq (neg_neg_of_pos hr) hs' (hf x)]
  split <;> simp [pow_succ]
  ring

theorem corner_special (F : Frame β ι) (m : β → Prop) (q : Space ι)
    (htq : ∀ i, F.coord q i ≠ 0) :
    1 ≤ special F m q (univ.filter fun i => F.coord q i < 0).card := by
  let k := (univ.filter fun i => F.coord q i < 0).card
  have hk : (∑ j, Stellar.digit (F.coord q j)) = k := by
    unfold k
    rw [card_filter]
    rfl
  obtain ⟨y,_⟩ := Stellar.marked_corner F m q htq hk
  have : Finite (markedBox F m q k) := by unfold markedBox; infer_instance
  exact Nat.card_pos_iff.mpr ⟨⟨y⟩,this⟩

end AlgebraicLifting.HStarV7
