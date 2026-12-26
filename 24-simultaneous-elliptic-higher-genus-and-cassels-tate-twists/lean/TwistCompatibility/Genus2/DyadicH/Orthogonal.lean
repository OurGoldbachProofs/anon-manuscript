import TwistCompatibility.Genus2.DyadicH.Points

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
local notation "𝔽" => ZMod 2
variable {r : Fin 5 → ℚ_[2]} {d x y : ℚ_[2]} {z : Fin 5 → Cl2}

def pairing (z w : Five) := ∑ i, hilbert2 (z i) (w i)

theorem comm (z w : Five) : pairing z w = pairing w z :=
  Finset.sum_congr rfl fun i _ => symm (z i) (w i)

theorem sym_add (a b c : Cl2) :
    hilbert2 (a+b) c = hilbert2 a c + hilbert2 b c := by
  simp [hilbert2]
  ring

theorem add_pair (z w u : Five) :
    pairing (z+w) u = pairing z u + pairing w u := by
  simp only [pairing,Pi.add_apply,sym_add,Finset.sum_add_distrib]

theorem symbol_gap {a b : Cl2} (hn : x ≠ y)
    (u : x ≠ 0 → a = cl2 x) (v : y ≠ 0 → b = cl2 y) :
    hilbert2 a b = hilbert2 a (cl2 (y-x)) + hilbert2 b (cl2 (x-y)) := by
  have hg := sub_ne_zero.mpr hn
  have ht := sub_ne_zero.mpr hn.symm
  have h : hilbert2 (a + cl2 (x-y)) (b + cl2 (y-x)) = 0 := by
    by_cases hx : x = 0
    · subst x
      rw [sub_zero] at ht
      rw [sub_zero,v ht,twice]
      simp [hilbert2]
    by_cases hy : y = 0
    · subst y
      rw [sub_zero] at hg
      rw [sub_zero,u hg,twice]
      simp [hilbert2]
    have hs := steinberg (div_ne_zero hx hg) (by
      rw [Ne,div_eq_one_iff_eq hg]
      exact fun h => hy (by linear_combination h))
    rw [show 1-x/(x-y) = y/(y-x) by rw [← neg_sub x y,div_neg]; field_simp; ring,
      cl_div hx hg,cl_div hy ht,← u hx,← v hy] at hs
    exact hs
  rw [← neg_sub x y,cl_neg hg] at h ⊢
  have aux : ∀ s t g : Cl2, hilbert2 (s+g) (t+((0,1,1)+g)) = 0 →
      hilbert2 s t = hilbert2 s ((0,1,1)+g) + hilbert2 t g := by decide +kernel
  exact aux _ _ _ h

theorem diagonal_pair (hz : ∑ i, z i = 0) : pairing z z = 0 := by
  have he (a : Cl2) : hilbert2 a a = a.2.1 := by
    revert a
    decide +kernel
  have hz' := congrArg (fun a : Cl2 => a.2.1) hz
  simp only [Prod.snd_sum,Prod.fst_sum,Prod.snd_zero,Prod.fst_zero] at hz'
  simp [pairing,he,hz']

theorem sym_zero (hu : ∑ i, z i = 0) (c : Cl2) : ∑ i, hilbert2 (z i) c = 0 := by
  have heq : ∑ i, hilbert2 (z i) c = hilbert2 (∑ i, z i) c := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, sym_add]
  rw [heq,hu]
  simp [hilbert2]

theorem pairing_rows (hr : Function.Injective r) (hd : d ≠ 0)
    {w : Fin 5 → Cl2} (hz : z ∈ rows r d) (hw : w ∈ rows r d) :
    pairing z w = 0 := by
  obtain ⟨a,_,_,ha⟩ := hz
  obtain ⟨b,_,_,hb⟩ := hw
  by_cases he : a = b
  · subst b
    rw [(unique hr hb).trans (unique hr ha).symm]
    exact diagonal_pair ha.1
  have hs (i : Fin 5) : hilbert2 (z i) (w i) =
      hilbert2 (z i) (cl2 (d*(b-a))) + hilbert2 (w i) (cl2 (d*(a-b))) := by
    have hn : d*(a-r i) ≠ d*(b-r i) :=
      fun h => he (sub_left_inj.mp (mul_left_cancel₀ hd h))
    have hh := symbol_gap (a := z i) (b := w i) hn
      (fun h => (ha.2 i (sub_ne_zero.mp (right_ne_zero_of_mul h))).trans
        (cl_mul hd (right_ne_zero_of_mul h)).symm)
      (fun h => (hb.2 i (sub_ne_zero.mp (right_ne_zero_of_mul h))).trans
        (cl_mul hd (right_ne_zero_of_mul h)).symm)
    rwa [← mul_sub,← mul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hh
  exact (Finset.sum_congr rfl (fun i _ => hs i)).trans (by
    rw [Finset.sum_add_distrib,sym_zero ha.1,sym_zero hb.1,add_zero])

theorem image_orthogonal (hr : Function.Injective r) (hd : d ≠ 0)
    {w : Fin 5 → Cl2} (hz : z ∈ image r d) (hw : w ∈ image r d) :
    pairing z w = 0 := by
  have aux (a : Fin 5 → Cl2) (ha : ∀ b ∈ rows r d, pairing b a = 0)
      (u : Fin 5 → Cl2) (hu : u ∈ image r d) : pairing u a = 0 := by
    induction hu using Submodule.span_induction with
    | mem b hb => exact ha b hb
    | zero => simp [pairing,hilbert2]
    | add b c _ _ h k => rw [add_pair,h,k,add_zero]
    | smul t b _ h =>
      rcases (show ∀ s : 𝔽, s = 0 ∨ s = 1 by decide +kernel) t with rfl|rfl
      · simp [pairing,hilbert2]
      rw [one_smul,h]
  apply aux _ _ z hz
  intro b hb
  rw [comm]
  exact aux _ (fun _ ht => pairing_rows hr hd ht hb) w hw

end TwistCompatibility.Genus2.DyadicH
