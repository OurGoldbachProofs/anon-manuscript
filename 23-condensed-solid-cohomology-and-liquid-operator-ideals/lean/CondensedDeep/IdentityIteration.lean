import CondensedDeep.IdentityFeedback

/-! A uniform finite estimate under any admissible sparse saving exponent.
Here the number of dimensions and the truncation index vary with that
exponent. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
open Module Finset
open CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Feedback
open Bootstrap Grass Descent Layers Newton
open scoped Classical

def lead (r : ℕ) (C : ℝ) := 2*((r:ℝ)+1)^2 * price r C

lemma lead_nn {C : ℝ} (hC : 0 ≤ C) (r : ℕ) : 0 ≤ lead r C :=
  mul_nonneg (by positivity) (price_nn hC _)

variable {q r l : ℕ} {a C : ℝ}

lemma local_degree (hl : l ≤ r) : l*(2*r-l) ≤ r^2 := by
  have hh : l*(2*r-l) + l*l = l*(2*r) := by rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  have h₂ : (l:ℤ)*(2*r) ≤ (r:ℤ)^2+(l:ℤ)*(l:ℤ) := by
    nlinarith only [sq_nonneg ((r:ℤ)-(l:ℤ))]
  have he : l*(2*r) ≤ r^2+l*l := by exact_mod_cast h₂
  omega

lemma average_fee (hC : 0 ≤ C) (a : ℝ) (hq : 11 ≤ q) (hr : 1 ≤ r)
    (hl : l ≤ r) {n z : ℝ} (hn : 0 ≤ n) (hz : z ≤ 2*(q:ℝ)^(l*(2*r-l))) :
    z * (((select a r l:ℝ)+1)^2 *
      ((n/(q:ℝ)^(l*(2*r-l))) * (price r C*(q:ℝ)^(width a r)))) ≤
      lead r C * n * (q:ℝ)^(width a r) := by
  have hp := price_nn hC r
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hc : (select a r l:ℝ) ≤ r := by exact_mod_cast (select_le a hr l).trans hl
  calc
    _ ≤ 2*(q:ℝ)^(l*(2*r-l)) * (((r:ℝ)+1)^2 *
        ((n/(q:ℝ)^(l*(2*r-l))) * (price r C*(q:ℝ)^(width a r)))) := by
      gcongr
    _ = _ := by unfold lead; field_simp

variable [Fact q.Prime] {V ι : Type} [AddCommGroup V] [Module (ZMod q) V]
    [Fintype V] [Fintype ι]

lemma local_fee (ha : 7/18 ≤ a) (ha' : a ≤ 2/5)
    (hC : 0 ≤ C) (hs : supply a C) (hq : 11 ≤ q) (hr : 1 ≤ r)
    (hl : l ≤ r) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → Module.End (ZMod q) V) (U : Spaces q V l) :
    HalfCost (fun i j => profile q l (select a r l) (test (fun i j => A i-A j) l U i j))
      (((select a r l:ℝ)+1)^2 * (((Fintype.card ι:ℝ)/(q:ℝ)^(l*(2*r-l))) *
        (price r C*(q:ℝ)^(width a r)))) := by
  let g (i : ι) := U.val.mkQ.comp ((A i).domRestrict U.val)
  have he : ∀ i j, g i - g j = U.val.mkQ.comp ((A i-A j).domRestrict U.val) := by
    intro i j
    ext x
    simp [g]
  have hu : finrank (ZMod q) (V ⧸ U.val) = 2*r-l := by
    have hh := U.val.finrank_quotient_add_finrank
    rw [hd,U.property] at hh
    omega
  have hl' := Blocks.width_bound
    (Nat.pow_le_pow_right (by omega : 0 < q) (local_degree hl))
  let _ := Fintype.ofFinite (V ⧸ U.val)
  have hc := full_profile (by omega : 3 ≤ q) U.property hu (by omega) (select_le a hr l)
    hl' g (mul_nonneg (price_nn hC _) (by positivity))
      (fun _ ht => feedback_fee ha ha' hC hs hq hr hl ht)
  have h₀ : (fun i j => profile q l (select a r l) (finrank (ZMod q) (g i-g j).ker)) =
      (fun i j => profile q l (select a r l) (test (fun i j => A i-A j) l U i j)) := by
    funext i j
    rw [he]
    rfl
  rw [← h₀]
  exact hc

theorem leading (ha : 7/18 ≤ a) (ha' : a ≤ 2/5)
    (hC : 0 ≤ C) (hs : supply a C) (hq : 11 ≤ q) (hr : 1 ≤ r)
    (hd : finrank (ZMod q) V = 2*r)
    (A : ι → Module.End (ZMod q) V) :
    HalfCost (fun i j => ((invariantSpaces r (A i-A j)).card:ℝ) / Fintype.card (Spaces q V r))
      (factor (r+1) * (lead r C * Fintype.card ι * (q:ℝ)^(width a r))) := by
  have hq' : 3 ≤ q := by omega
  have hp := lead_nn hC r
  rw [← mean_collision (fun i j => A i-A j) r]
  refine collision _ (by exact_mod_cast (show 2 ≤ q by omega)) _ (select a r)
    (fun l _ => test_le _ l) (by positivity) ?_
    (flag_transfer _ hq' hd)
  intro l hl
  have hz := spaces_pos hq' hd (show l ≤ 2*r by omega)
  have hv := subspace_count hq' hd (show l ≤ 2*r by omega)
  rw [Nat.card_eq_fintype_card] at hv
  have hv' : (Fintype.card (Spaces q V l):ℝ) ≤ 2*(q:ℝ)^(l*(2*r-l)) := by
    exact_mod_cast hv
  have hb := price_nn hC r
  have h := Approx.average hz (by positivity) _ (local_fee ha ha' hC hs hq hr hl hd A)
  exact h.mono (average_fee hC a hq hr hl (Nat.cast_nonneg _) hv')

end CondensedDeep.Feedback
