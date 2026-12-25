import CondensedDeep.IdentityDegree
import CondensedDeep.IdentityFlags

/-! Explicit cost of the averaged monic profiles at every dimension
on the Grassmannian, for any assignment of endomorphisms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
open Finset Module
open CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Approx
open scoped Classical
open Degree Layers Newton Grass Descent

variable {ι : Type} [Fintype ι]

theorem average {α : Type} [Fintype α] (ha : 0 < (Fintype.card α:ℝ))
    {B : ℝ} (hb : 0 ≤ B) (M : α → ι → ι → ℝ) (h : ∀ u, HalfCost (M u) B) :
    HalfCost (fun i j => (Fintype.card α:ℝ)⁻¹ * ∑ u, M u i j)
      (Fintype.card α * B) := by
  refine ((HalfCost.sum hb h).scale (Fintype.card α:ℝ)⁻¹).mono ?_
  rw [abs_of_pos (inv_pos.mpr ha)]
  exact le_of_eq (by field_simp)

def multiplier (r : ℕ) : ℝ := 2*((r:ℝ)+1)^2 * Blocks.price (Limit.dim r)

lemma multiplier_nn (r : ℕ) : 0 ≤ multiplier r :=
  mul_nonneg (by positivity) (Blocks.price_nn _)

lemma compare {r l q : ℕ} (hq : 11 ≤ q) (hl : l ≤ r)
    {n a : ℝ} (hn : 0 ≤ n) (ha : a ≤ 2*(q:ℝ)^(l*(2*r-l))) :
    a * (((cut r l:ℝ)+1)^2 *
      ((n/(q:ℝ)^(l*(2*r-l))) * (Blocks.price (Limit.dim r)*(q:ℝ)^(Limit.width r)))) ≤
      multiplier r * n * (q:ℝ)^(Limit.width r) := by
  have hp := Blocks.price_nn (Limit.dim r)
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hc : (cut r l:ℝ) ≤ r := by exact_mod_cast (cut_le r l).trans hl
  calc
    _ ≤ 2*(q:ℝ)^(l*(2*r-l)) * (((r:ℝ)+1)^2 *
        ((n/(q:ℝ)^(l*(2*r-l))) * (Blocks.price (Limit.dim r)*(q:ℝ)^(Limit.width r)))) := by
      gcongr
    _ = _ := by unfold multiplier; field_simp

variable {q r l : ℕ} [Fact q.Prime] {V : Type} [AddCommGroup V] [Module (ZMod q) V] [Fintype V]

lemma one_space (A : ι → Module.End (ZMod q) V) (hq : 11 ≤ q)
    (hr : 1 ≤ r) (hd : finrank (ZMod q) V = 2*r)
    (hl : l ≤ r) (U : Spaces q V l) :
    HalfCost (fun i j => profile q l (cut r l) (test (fun i j => A i-A j) l U i j))
      (((cut r l:ℝ)+1)^2 * (((Fintype.card ι:ℝ)/(q:ℝ)^(l*(2*r-l))) *
        (Blocks.price (Limit.dim r)*(q:ℝ)^(Limit.width r)))) := by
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
    (Nat.pow_le_pow_right (by omega : 0 < q) (local_dim hl))
  let _ := Fintype.ofFinite (V ⧸ U.val)
  have hc := full_profile (by omega : 3 ≤ q) U.property hu (by omega) (cut_le r l)
    hl' g (mul_nonneg (Blocks.price_nn _) (by positivity)) (fun _ ht => layer_fee hq hr hl ht)
  have h₀ : (fun i j => profile q l (cut r l) (finrank (ZMod q) (g i-g j).ker)) =
      (fun i j => profile q l (cut r l) (test (fun i j => A i-A j) l U i j)) := by
    funext i j
    rw [he]
    rfl
  rw [← h₀]
  exact hc

theorem all_spaces (A : ι → Module.End (ZMod q) V) (hq : 11 ≤ q)
    (hr : 1 ≤ r) (hd : finrank (ZMod q) V = 2*r) (hl : l ≤ r) :
    HalfCost (mean (test (fun i j => A i-A j)) l (profile q l (cut r l)))
      (multiplier r * Fintype.card ι * (q:ℝ)^(Limit.width r)) := by
  have hq' : 3 ≤ q := by omega
  have hs := spaces_pos hq' hd (show l ≤ 2*r by omega)
  have hv := subspace_count hq' hd (show l ≤ 2*r by omega)
  rw [Nat.card_eq_fintype_card] at hv
  have hv' : (Fintype.card (Spaces q V l):ℝ) ≤ 2*(q:ℝ)^(l*(2*r-l)) := by
    exact_mod_cast hv
  have hp := Blocks.price_nn (Limit.dim r)
  have h := average hs (by positivity) _ (one_space A hq hr hd hl)
  exact h.mono (compare hq hl (Nat.cast_nonneg _) hv')

theorem approximate (A : ι → Module.End (ZMod q) V) (hq : 11 ≤ q)
    (hr : 1 ≤ r) (hd : finrank (ZMod q) V = 2*r)
    : HalfCost (mean (test (fun i j => A i-A j)) r (fun z => if z = r then 1 else 0))
      (factor (r+1) * (multiplier r * Fintype.card ι * (q:ℝ)^(Limit.width r))) := by
  have hp := multiplier_nn r
  exact collision _ (by exact_mod_cast (show 2 ≤ q by omega)) _ (cut r)
    (fun l _ => test_le _ l) (by positivity)
    (fun _ hl => all_spaces A hq hr hd hl) (flag_transfer _ (by omega) hd)

end CondensedDeep.Approx
