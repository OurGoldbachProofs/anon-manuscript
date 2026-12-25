import CondensedDeep.IdentityIteration

/-! Exact-nullity layers for arbitrary assignments of endomorphisms. -/

noncomputable section
namespace CondensedDeepExt.C3Layer

open Finset Module
open CondensedAnalytic.OperatorIdeals.C3
open CondensedDeep CondensedDeep.Grass CondensedDeep.Descent
open CondensedDeep.Newton CondensedDeep.Layers
open scoped Classical

variable {q r l t : ℕ} {a C : ℝ}

lemma power_identity (hl : l ≤ r) (ht : t ≤ l) (a : ℝ) :
    2*(((l-t)*(2*r-l+t):ℕ):ℝ)+(saving l (2*r-l) t:ℝ)*(2-a)+1 =
      2*(l:ℝ)*(2*r-l)-a*t*(2*r-2*l+t)+1 := by
  unfold saving
  rw [Nat.cast_mul,Nat.cast_sub ht,Nat.cast_add,Nat.cast_sub (by omega : l ≤ 2*r)]
  rw [Nat.cast_mul t,Nat.cast_add,Nat.cast_sub (by omega : l ≤ 2*r-l),
    Nat.cast_sub (by omega : l ≤ 2*r)]
  push_cast
  ring

variable [Fact q.Prime] {V ι : Type} [AddCommGroup V] [Module (ZMod q) V]
    [Fintype V] [Fintype ι]

/-- Cancel the positive monomial on the exact-nullity stratum. The resulting
bound permits independent coefficients at every nullity. -/
theorem point (hs : Feedback.supply a C) (hq : 11 ≤ q) (hl : l ≤ r)
    (ht : t ≤ l) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → Module.End (ZMod q) V) (U : Spaces q V l) :
    HalfCost (fun i j => if test (fun i j => A i-A j) l U i j = t then 1 else 0)
      (((Fintype.card ι:ℝ)/(q:ℝ)^(l*(2*r-l))) *
        (Feedback.price r C * (q:ℝ)^(2*(l:ℝ)*(2*r-l)-a*t*(2*r-2*l+t)+1))) := by
  let g (i : ι) := U.val.mkQ.comp ((A i).domRestrict U.val)
  have e (i j : ι) : g i - g j = U.val.mkQ.comp ((A i-A j).domRestrict U.val) := by
    ext x
    simp [g]
  have hu : finrank (ZMod q) (V ⧸ U.val) = 2*r-l := by
    have hh := U.val.finrank_quotient_add_finrank
    rw [hd,U.property] at hh
    omega
  let _ := Fintype.ofFinite (V ⧸ U.val)
  have hp := size_pos (by exact_mod_cast (show 2 ≤ q by omega) : 2 ≤ (q:ℝ)) l l t
  obtain ⟨D,ft,de,z,hD,hz,hi,hb⟩ := Feedback.acquired hs hq
    ((l-t)*(2*r-l+t)) (saving l (2*r-l) t) r hp.le
  have hL := Blocks.width_bound
    (Nat.pow_le_pow_right (by omega : 0 < q) (Feedback.local_degree hl))
  have h := stratum (by omega : 3 ≤ q) U.property hu (by omega) le_rfl ht hL g hD hz hi
  have hscaled := (h.mono (mul_le_mul_of_nonneg_left hb
    (by positivity : (0:ℝ) ≤ (Fintype.card ι:ℝ)/(q:ℝ)^(l*(2*r-l))))).scale
      (size q l l t)⁻¹
  have hprofile : profile q l l t = size q l l t := by
    simp [profile_split _ le_rfl,size]
  have he : (fun i j => (size q l l t)⁻¹ *
      (if finrank (ZMod q) (g i-g j).ker = t then profile q l l t else 0)) =
      (fun i j => if test (fun i j => A i-A j) l U i j = t then (1:ℝ) else 0) := by
    funext i j
    rw [e,hprofile,mul_ite,inv_mul_cancel₀ hp.ne',mul_zero]
    rfl
  rw [he,abs_of_pos (inv_pos.mpr hp),power_identity hl ht] at hscaled
  refine hscaled.mono (le_of_eq ?_)
  rw [← mul_assoc _ _ (size q l l t),mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]

/-- Averaging over subspaces cancels the cardinality gain in translation
pullback and preserves the linear coloring factor. -/
theorem layer (hC : 0 ≤ C) (hs : Feedback.supply a C) (hq : 11 ≤ q)
    (hl : l ≤ r) (ht : t ≤ l) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → Module.End (ZMod q) V) :
    HalfCost (mean (test (fun i j => A i-A j)) l (fun z => if z = t then 1 else 0))
      (2 * Feedback.price r C * Fintype.card ι * (q:ℝ)^(2*(l:ℝ)*(2*r-l)-a*t*(2*r-2*l+t)+1)) := by
  have hv := subspace_count (by omega : 3 ≤ q) hd (show l ≤ 2*r by omega)
  rw [Nat.card_eq_fintype_card] at hv
  have hu : (Fintype.card (Spaces q V l):ℝ) ≤ 2*(q:ℝ)^(l*(2*r-l)) := by
    exact_mod_cast hv
  have hp := Feedback.price_nn hC r
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hb : 0 ≤ ((Fintype.card ι:ℝ)/(q:ℝ)^(l*(2*r-l))) *
      (Feedback.price r C * (q:ℝ)^(2*(l:ℝ)*(2*r-l)-a*t*(2*r-2*l+t)+1)) := by positivity
  have hz := spaces_pos (by omega : 3 ≤ q) hd (show l ≤ 2*r by omega)
  refine (Approx.average hz hb _ (point hs hq hl ht hd A)).mono
    ((mul_le_mul_of_nonneg_right hu hb).trans_eq ?_)
  field_simp

end CondensedDeepExt.C3Layer
