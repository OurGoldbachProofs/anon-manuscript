import CondensedZenith.DirectBudget
import CondensedZenith.DirectFlag
import CondensedApex.ProjectionProfiles

/-! Exact finite half-cost of a family of distinct rectangular matrices. -/

noncomputable section
open Module Finset CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedAnalytic.OperatorIdeals.C3 CondensedApex.Projection
open scoped Classical
namespace CondensedZenith.Direct

variable {q r l b : ℕ} [Fact q.Prime] {V Y ι : Type}
    [AddCommGroup V] [AddCommGroup Y] [Module (ZMod q) V] [Module (ZMod q) Y]
    [Fintype V] [Fintype Y] [Fintype ι]

theorem one_restriction (hq : 3 ≤ q) (hb : finrank (ZMod q) Y = b)
    (A : ι → V →ₗ[ZMod q] Y) (U : Spaces q V l) :
    HalfCost (fun i j => profile q l 0 (read A l U i j)) (cost q (Fintype.card ι) b l) := by
  let g (i : ι) := (A i).domRestrict U.val
  have hk : 0 < q^sampling b l := pow_pos (by omega) _
  have h := (rectangular hq U.property hb hk g).scale (profile q l 0 0)
  rw [Nat.cast_pow] at h
  have he (i j : ι) : read A l U i j = finrank (ZMod q) (g i - g j).ker := rfl
  simp_rw [he,indicator U.property]
  refine h.mono (mul_le_mul_of_nonneg_right ?_ (by unfold rate; positivity))
  exact profile_bound (by exact_mod_cast (show 2 ≤ q by omega)) (Nat.zero_le l) le_rfl

theorem all_restrictions (hq : 3 ≤ q) (hn : finrank (ZMod q) V = 2*r)
    (hb : finrank (ZMod q) Y = 3*r) (A : ι → V →ₗ[ZMod q] Y) (hl : l ≤ 2*r) :
    HalfCost (Descent.mean (read A) l (profile q l 0))
      (leadingFactor (3*r) * Fintype.card ι * (q:ℝ)^allocation r) := by
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have h := subspace_count hq hn hl
  rw [Nat.card_eq_fintype_card] at h
  have hh : (Fintype.card (Spaces q V l):ℝ) ≤ 2*(q:ℝ)^(l*(2*r-l)) := by exact_mod_cast h
  have hc : 0 ≤ cost q (Fintype.card ι) (3*r) l := by
    unfold cost rate
    exact mul_nonneg (Layers.size_pos hp _ _ _).le (by positivity)
  refine (Approx.average (spaces_pos hq hn hl) hc _ (one_restriction hq hb A)).mono
    ((estimate (by linarith) (by omega : l ≤ 3*r) (Nat.cast_nonneg _) hh).trans ?_)
  rw [← Real.rpow_natCast (q:ℝ) (allocation r)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (budget hl))
    (mul_nonneg (leadingFactor_pos _).le (Nat.cast_nonneg _))

def multiplier (r : ℕ) := Descent.factor (2*r+1) * leadingFactor (3*r)

theorem distinct [DecidableEq ι] (hq : 3 ≤ q)
    (hn : finrank (ZMod q) V = 2*r) (hb : finrank (ZMod q) Y = 3*r)
    (A : ι → V →ₗ[ZMod q] Y) (ha : Function.Injective A) :
    HalfCost (eye (ι := ι)) (multiplier r * Fintype.card ι * (q:ℝ)^allocation r) := by
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have ht := leadingFactor_pos (3*r)
  have eq : eye (ι := ι) = Descent.mean (read A) (2*r) (delta (2*r)) := (top hq hn A ha).symm
  rw [eq,multiplier,mul_assoc (Descent.factor _),mul_assoc (Descent.factor _)]
  refine Descent.collision _ hp _ (fun _ => 0) (fun l _ => read_le A l)
    (by positivity) (fun _ hl => all_restrictions hq hn hb A hl) ?_
  intro l hl k hk
  exact ⟨delta k,fun z _ => bounded hq k z,interchange hq hn A hl hk.le⟩

end CondensedZenith.Direct
