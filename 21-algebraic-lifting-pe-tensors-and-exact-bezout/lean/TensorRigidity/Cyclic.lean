import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Cyclic
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

abbrev Word (p : ℕ) := ZMod p → ℕ

def shift (u : ZMod p) (w : Word p) : Word p := fun i => w (i + u)

def center (p : ℕ) : Word p := fun _ => 1

theorem shift_add (u v : ZMod p) (w : Word p) :
    shift u (shift v w) = shift (u+v) w := by
  funext i
  simp only [shift, add_assoc]

theorem free_shift (w : Word p) (hd : ∑ i, w i = p) (hn : w ≠ center p) :
    Function.Injective (fun u => shift u w) := by
  intro u v e
  by_contra h
  have hΔ : u - v ≠ 0 := sub_ne_zero.mpr h
  have hi (i : ZMod p) : w (i + (u-v)) = w i := by
    have ht := congrFun e (i-v)
    simp only [shift] at ht
    rw [show i + (u-v) = i-v+u by ring, ht, sub_add_cancel]
  have step (n : ℕ) : w (n * (u-v)) = w 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hi, ih]
  have hc (i : ZMod p) : w i = w 0 := by
    have ha := step (i / (u-v)).val
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hΔ] at ha
    exact ha
  have hh : p * w 0 = p := by
    simpa only [hc, sum_const, card_univ, ZMod.card, smul_eq_mul] using hd
  have ho : w 0 = 1 :=
    Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (hh.trans (mul_one p).symm)
  exact hn (funext fun i => (hc i).trans ho)

variable {K : Type} [Field K] [CharP K p]

def orbit (w : Word p) := univ.image (fun u => shift u w)

theorem orbit_zero (F : Word p → K) (hf : ∀ u w, F (shift u w) = F w)
    (w : Word p) (hd : ∑ i, w i = p) (hn : w ≠ center p) :
    ∑ v ∈ orbit w, (v 0 : K) * F v = 0 := by
  rw [orbit, sum_image (free_shift w hd hn).injOn]
  simp only [hf, ← sum_mul]
  simp only [shift, zero_add, ← Nat.cast_sum, hd, CharP.cast_eq_zero, zero_mul]

theorem off_center (F : Word p → K) (hf : ∀ u w, F (shift u w) = F w)
    (S : Finset (Word p)) (hs : ∀ u, ∀ w ∈ S, shift u w ∈ S)
    (hd : ∀ w ∈ S, ∑ i, w i = p) (hn : center p ∉ S) :
    ∑ w ∈ S, (w 0 : K) * F w = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | ⟨w, hw⟩
    · rw [he, sum_empty]
    have sub : orbit w ⊆ S := by
      intro v hv
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      exact hs a w hw
    have wm : w ∈ orbit w :=
      mem_image.mpr ⟨0,mem_univ _, funext fun i => by simp [shift]⟩
    rw [← sum_sdiff sub, orbit_zero F hf w (hd w hw) (fun e => hn (e ▸ hw)), add_zero]
    refine ih _ (sdiff_ssubset sub ⟨w,wm⟩) ?_
      (fun _ hx => hd _ (mem_sdiff.mp hx).1) (fun h => hn (mem_sdiff.mp h).1)
    intro u x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hs _ _ h1, fun hm => h2 ?_⟩
    obtain ⟨v,_,hv⟩ := mem_image.mp hm
    have he := congrArg (shift (-u)) hv
    rw [shift_add, shift_add, neg_add_cancel] at he
    exact mem_image.mpr ⟨_,mem_univ _,he.trans (funext fun i => by simp [shift])⟩

/-- The coefficient of degree p-1 with the derivative in slot zero.
The summation set may also include indices equal to p. -/
theorem weighted_derivative (F : Word p → K) (hf : ∀ u w, F (shift u w) = F w)
    (S : Finset (Word p)) (hs : ∀ u, ∀ w ∈ S, shift u w ∈ S)
    (hd : ∀ w ∈ S, ∑ i, w i = p) (hc : center p ∈ S) :
    ∑ w ∈ S, (w 0 : K) * F w = F (center p) := by
  have ht : ∀ u, ∀ w ∈ S.erase (center p), shift u w ∈ S.erase (center p) := by
    intro u w hw
    obtain ⟨hne,hm⟩ := mem_erase.mp hw
    refine mem_erase.mpr ⟨fun e => hne ?_, hs _ _ hm⟩
    funext i
    have h := congrFun e (i-u)
    simpa only [shift, sub_add_cancel, center] using h
  rw [← add_sum_erase _ _ hc, off_center F hf _ ht
    (fun w h => hd w (mem_erase.mp h).2) (notMem_erase _ _)]
  simp [center]

end TensorRigidity.Cyclic
