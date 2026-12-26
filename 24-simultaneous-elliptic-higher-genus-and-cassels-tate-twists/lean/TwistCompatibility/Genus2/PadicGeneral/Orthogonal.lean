import TwistCompatibility.Genus2.PadicGeneral.Points
import TwistCompatibility.Elliptic.Padic.Hilbert

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}

def pairing (e : 𝔽) (z w : Fin 5 → SC) := ∑ i, symbol e (z i) (w i)

theorem symm (e : 𝔽) (z w : Fin 5 → SC) : pairing e z w = pairing e w z := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [symbol]
  ring

theorem sym_add (e : 𝔽) (a b c : SC) :
    symbol e (a+b) c = symbol e a c + symbol e b c := by
  simp [symbol]
  ring

theorem add_pair (e : 𝔽) (z w u : Fin 5 → SC) :
    pairing e (z+w) u = pairing e z u + pairing e w u := by
  simp only [pairing,Pi.add_apply,sym_add,Finset.sum_add_distrib]

theorem symbol_gap (hp : p ≠ 2) {a b : SC} (hn : x ≠ y)
    (u : x ≠ 0 → a = cl x) (v : y ≠ 0 → b = cl y) :
    symbol (bit (-1 : ZMod p)) a b =
      symbol (bit (-1 : ZMod p)) a (cl (y-x)) + symbol (bit (-1 : ZMod p)) b (cl (x-y)) := by
  have hg := sub_ne_zero.mpr hn
  have h : symbol (bit (-1 : ZMod p)) (a + cl (x-y)) (b + cl (y-x)) = 0 := by
    by_cases ha : a = b
    · rw [← neg_sub x y, cl_neg hg,mn,← ha,diagonal]
    have h' : x ≠ x-y → b = cl (x-(x-y)) := by
      rw [sub_sub_cancel]
      exact fun h => v (fun e => h (by rw [e,sub_zero]))
    rcases pair_depth hp hg u h' ha with ht | ht | ht
    · rw [ht,twice]; simp [symbol]
    · rw [ht,neg_sub,twice]; simp [symbol]
    rw [← neg_sub x y]
    simp only [symbol,Prod.fst_add,ht.1,ht.2,parity_same (norm_neg (x-y)),
      CharTwo.add_self_eq_zero,zero_mul,mul_zero]
  rw [← neg_sub x y,cl_neg hg,mn] at h ⊢
  have aux : ∀ (e : 𝔽) (s t g : SC), symbol e (s+g) (t+((0,e)+g)) = 0 →
      symbol e s t = symbol e s ((0,e)+g) + symbol e t g := by decide +kernel
  exact aux _ _ _ _ h

theorem diagonal_pair (e : 𝔽) (hz : ∑ i, z i = 0) : pairing e z z = 0 := by
  have he (a : SC) : symbol e a a = e * a.1 := by
    revert a e
    decide +kernel
  have hz' := congrArg Prod.fst hz
  simp only [Prod.fst_sum,Prod.fst_zero] at hz'
  simp [pairing,he,← Finset.mul_sum,hz']

theorem pairing_rows (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {w : Fin 5 → SC} (hz : z ∈ rows r d) (hw : w ∈ rows r d) :
    pairing (bit (-1 : ZMod p)) z w = 0 := by
  obtain ⟨a,_,_,ha⟩ := hz
  obtain ⟨b,_,_,hb⟩ := hw
  by_cases he : a = b
  · subst b
    rw [(unique hr hb).trans (unique hr ha).symm]
    exact diagonal_pair _ ha.1
  let e := bit (-1 : ZMod p)
  have hs (i : Fin 5) : symbol e (z i) (w i) =
      symbol e (z i) (cl (d*(b-a))) + symbol e (w i) (cl (d*(a-b))) := by
    have hn : d*(a-r i) ≠ d*(b-r i) :=
      fun h => he (sub_left_inj.mp (mul_left_cancel₀ hd h))
    have hh := symbol_gap hp (a := z i) (b := w i) hn
      (fun h => (ha.2 i (sub_ne_zero.mp (right_ne_zero_of_mul h))).trans
        (cl_mul hd (right_ne_zero_of_mul h)).symm)
      (fun h => (hb.2 i (sub_ne_zero.mp (right_ne_zero_of_mul h))).trans
        (cl_mul hd (right_ne_zero_of_mul h)).symm)
    rwa [← mul_sub,← mul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hh
  have sum0 (u : Fin 5 → SC) (hu : ∑ i, u i = 0) (c : SC) :
      ∑ i, symbol e (u i) c = 0 := by
    have heq : ∑ i, symbol e (u i) c = symbol e (∑ i, u i) c := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, sym_add]
    rw [heq,hu]
    simp [symbol]
  exact (Finset.sum_congr rfl (fun i _ => hs i)).trans (by
    rw [Finset.sum_add_distrib,sum0 z ha.1,sum0 w hb.1,add_zero])

theorem image_orthogonal (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {w : Fin 5 → SC} (hz : z ∈ image r d) (hw : w ∈ image r d) :
    pairing (bit (-1 : ZMod p)) z w = 0 := by
  let e := bit (-1 : ZMod p)
  have aux (a : Fin 5 → SC) (ha : ∀ b ∈ rows r d, pairing e b a = 0)
      (u : Fin 5 → SC) (hu : u ∈ image r d) : pairing e u a = 0 := by
    induction hu using Submodule.span_induction with
    | mem b hb => exact ha b hb
    | zero => simp [pairing,symbol]
    | add b c _ _ h k => rw [add_pair,h,k,add_zero]
    | smul t b _ h =>
      rcases (show ∀ s : 𝔽, s = 0 ∨ s = 1 by decide +kernel) t with rfl|rfl
      · simp [pairing,symbol]
      rw [one_smul,h]
  apply aux _ _ z hz
  intro b hb
  rw [symm]
  exact aux _ (fun _ ht => pairing_rows hp hr hd ht hb) w hw

end TwistCompatibility.Genus2.PadicGeneral
