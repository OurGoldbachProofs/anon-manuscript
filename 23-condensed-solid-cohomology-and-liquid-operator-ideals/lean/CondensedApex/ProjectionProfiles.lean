import CondensedApex.ProjectionDegree
import CondensedDeep.IdentityApprox
import CondensedDeep.IdentityRead

/-! Only the monic profile supported on injective differences is used.
Grassmannian flag transfer then recovers the collision count exactly. -/

noncomputable section
namespace CondensedApex.Projection
open CondensedDeep CondensedDeep.Newton CondensedDeep.Grass
open CondensedAnalytic.OperatorIdeals.C3
open Module Finset
open scoped Classical

variable {q l r : ℕ} [Fact q.Prime]
    {V : Type} [AddCommGroup V] [Module (ZMod q) V]
    {ι : Type} [Fintype ι]

lemma indicator {U : Type} [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
    (hu : finrank (ZMod q) U = l) (A : U →ₗ[ZMod q] V) :
    profile q l 0 (finrank (ZMod q) A.ker) = profile q l 0 0 * full A := by
  have he : finrank (ZMod q) A.ker = 0 ↔ Function.Injective A :=
    Submodule.finrank_eq_zero.trans LinearMap.ker_eq_bot
  by_cases h : Function.Injective A
  · rw [he.mpr h,full,ite_eq_left h,mul_one]
  rw [full,ite_eq_right h,mul_zero]
  exact profile_zero _ (Nat.pos_of_ne_zero (he.not.mpr h)) (A.ker.finrank_le.trans hu.le)

variable [Fintype V]

def profilePrice (r l q : ℕ) (n : ℝ) :=
  Layers.size q l 0 0 * rate ((q:ℝ)^depth r l) ((q:ℝ)^(l*(2*r-l)))
    ((q:ℝ)^(l*l)) n ((l:ℝ)*↑(2*r-l:ℕ)*q+2)

lemma local_profile (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → Module.End (ZMod q) V) (U : Spaces q V l) :
    HalfCost (fun i j => profile q l 0 (test (fun i j => A i-A j) l U i j))
      (profilePrice r l q (Fintype.card ι)) := by
  let g (i : ι) := U.val.mkQ.comp ((A i).domRestrict U.val)
  have hd' := U.val.finrank_quotient_add_finrank
  rw [hd,U.property] at hd'
  have hu : finrank (ZMod q) (V ⧸ U.val) = 2*r-l := by omega
  let _ := Fintype.ofFinite (V ⧸ U.val)
  have hk : 0 < q^depth r l := pow_pos (by omega) _
  have h := (rectangular hq U.property hu hk g).scale (profile q l 0 0)
  rw [Nat.cast_pow] at h
  have he (i j : ι) : test (fun i j => A i-A j) l U i j = finrank (ZMod q) (g i - g j).ker := by
    have hh : g i - g j = U.val.mkQ.comp ((A i-A j).domRestrict U.val) := by
      ext x
      simp [g]
    rw [hh]
    rfl
  simp_rw [he,indicator U.property]
  refine h.mono (mul_le_mul_of_nonneg_right ?_ (by unfold rate; positivity))
  exact profile_bound (by exact_mod_cast (show 2 ≤ q by omega)) (Nat.zero_le l) le_rfl

theorem leading (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → Module.End (ZMod q) V) :
    HalfCost (fun i j => ((invariantSpaces r (A i-A j)).card:ℝ) / Fintype.card (Spaces q V r))
      (Descent.factor (r+1) * (leadingFactor r * Fintype.card ι * (q:ℝ)^width r)) := by
  have hp := leadingFactor_pos r
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  rw [← mean_collision (fun i j => A i-A j) r]
  refine Descent.collision _ hq' _ (fun _ => 0)
    (fun l _ => test_le _ l) (by positivity) ?_ (flag_transfer _ hq hd)
  intro l hl
  have hh := subspace_count hq hd (show l ≤ 2*r by omega)
  rw [Nat.card_eq_fintype_card] at hh
  have hh' : (Fintype.card (Spaces q V l):ℝ) ≤ 2*(q:ℝ)^(l*(2*r-l)) := by exact_mod_cast hh
  have hn : 0 ≤ profilePrice r l q (Fintype.card ι) := by
    unfold profilePrice rate
    exact mul_nonneg (Layers.size_pos hq' _ _ _).le (by positivity)
  have ht := Approx.average (spaces_pos hq hd (show l ≤ 2*r by omega))
    hn _ (local_profile hq hd A)
  exact ht.mono (price_bound (by linarith) hl (Nat.cast_nonneg _) hh')

end CondensedApex.Projection
