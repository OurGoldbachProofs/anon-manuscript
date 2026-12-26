import CondensedZenith.LowerProjection

/-! An integer witness for the lower sum of cube roots at a ray. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Finset
open scoped Classical

structure Ray where
  top : I → ℕ
  bot : ℕ

def Ray.tail (r : Ray) : I → ℕ := ![r.top 1,r.top 2,r.top 3,r.bot]
def Ray.norm (r : Ray) : Vec := fun i => (r.tail i : ℝ) / r.top 0

def Ray.passes (r : Ray) :=
  r.bot = 0 ∨ ∃ n : I → ℕ, 764979385800 ≤ ∑ i, n i ∧
    ∀ i, n i ^ 3 * r.bot ≤ r.top i * (10^11)^3
def checkedRay (z : Vec) := ∃ r : Ray, 0 < r.top 0 ∧ r.norm = z ∧ r.passes

variable {r : Ray} {z : Vec}

lemma clearScale (hr : 0 < r.top 0) (i : I) :
    r.norm i * r.top 0 = r.tail i :=
  div_mul_cancel₀ _ (by exact_mod_cast hr.ne')

lemma clearMass (hr : 0 < r.top 0) (i : I) :
    unproject r.norm i = (r.top i : ℝ) / r.bot := by
  have hp : (r.top 0 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  fin_cases i <;> simp [unproject,Ray.norm,Ray.tail,hp,div_div_div_cancel_right₀]

lemma lowerDigit {n a d : ℕ} (hd : 0 < d) (hn : n^3 * d ≤ a * (10^11)^3) :
    (n:ℝ)/10^11 ≤ root ((a:ℝ)/d) := by
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [root_cube (by positivity),div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hn

theorem digitsSound (h : checkedRay z) (hd : 0 < z 3) :
    floorPrice ≤ ∑ i, root (unproject z i) := by
  obtain ⟨s,hs,rfl,hp⟩ := h
  have hb : 0 < s.bot := by
    by_contra! hn
    simp [Ray.norm,Ray.tail,Nat.eq_zero_of_le_zero hn] at hd
  obtain ⟨n,hn,hc⟩ := hp.resolve_left hb.ne'
  refine le_trans (b := ∑ i, (n i : ℝ) / 10^11) ?_ ?_
  · rw [floorPrice,← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hn
  refine sum_le_sum fun i _ => ?_
  rw [clearMass hs]
  exact lowerDigit hb (hc i)

end CondensedZenith.Anisotropic
