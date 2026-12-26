import CondensedCrown.LowerCuts
import CondensedCrown.LowerOrthant

noncomputable section
open Finset Matrix CondensedZenith.Anisotropic CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
namespace CondensedCrown.Tuned

open scoped Classical

def bound : ℝ := 7649806341075000/10^15

def digitAt (r : Ray) (i : I) :=
  let a := r.top i * (10^15)^3 / r.bot
  newton a (2^((a.log2+3)/3))

def passes (r : Ray) := r.bot = 0 ∨
  (7649806341075000 ≤ ∑ i, digitAt r i) ∧
    ∀ i, digitAt r i ^ 3 * r.bot ≤ r.top i * (10^15)^3 ∧
      r.top i * (10^15)^3 < (digitAt r i + 1)^3 * r.bot

lemma pass_bound {r : Ray} (h : passes r) (hr : 0 < r.top 0) (hd : 0 < r.norm 3) :
    bound ≤ ∑ i, root (unproject r.norm i) := by
  have hb : 0 < r.bot := by
    by_contra! hz
    simp [Ray.norm,Ray.tail,Nat.eq_zero_of_le_zero hz] at hd
  obtain ⟨hs,hc⟩ := h.resolve_left hb.ne'
  refine le_trans (b := ∑ i, (digitAt r i : ℝ) / 10^15) ?_ ?_
  · rw [bound,← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hs
  refine sum_le_sum fun i _ => ?_
  rw [clearMass hr]
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [root_cube (by positivity),div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (hc i).1

def verify (m : Masks) (s : Cone) : DataTree → Prop
  | .leaf => ∀ r ∈ s.rays, passes r
  | .add a child => tests m a ∧ verify m (step s (cutRow a)) child
  | .fork g l r => verify (narrow m g true) s l ∧ verify (narrow m g false) s r

def tunedPass (t : DataTree) := verify originals (step firstCone (cutRow initialForm)) t

def charges (x y : I → Vec) : Vec := fun i => sizeAt weight (x i) (y i)

lemma start {x y : I → Vec} (hf : frame x y) (ha : Antitone (charges x y)) :
    feasible startPlanes (charges x y) := by
  rw [startFeasible]
  refine ⟨sub_nonneg.mpr (ha (by decide : (0:I) ≤ 1)),sub_nonneg.mpr (ha (by decide : (1:I) ≤ 2)),
    sub_nonneg.mpr (ha (by decide : (2:I) ≤ 3)),minimum_atom dominates hf _,
    (frameTotal hf).trans (sum_le_sum fun i _ => ?_)⟩
  have hg (a : Vec) : (∑ k, wt k * |a k|) ≤ ∑ k, weight k * |a k| :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (dominates k) (abs_nonneg _)
  have hn (a : Vec) : 0 ≤ ∑ k, wt k * |a k| :=
    sum_nonneg fun k _ => mul_nonneg (wtPos _).le (abs_nonneg _)
  simp only [masses,CondensedZenith.Anisotropic.bill,mass_rank,lengthV,lift,abs_mul,
    abs_of_pos (wtPos _)]
  exact mul_le_mul (hg _) (hg _) (hn _) ((hn _).trans (hg _))

end CondensedCrown.Tuned
