import CondensedZenith.DirectFlag
import CondensedApex.ProjectionWeights

/-! The first level above a prescribed sequence of thresholds has
both a point signal and an open-rank signal. -/

noncomputable section
open Module Finset CondensedDeep CondensedDeep.Grass CondensedDeep.Newton
open CondensedDeep.Descent CondensedApex.Projection CondensedZenith.Direct
open scoped Classical
namespace CondensedZenith.Fake

variable {q n l : ℕ} [Fact q.Prime] {V Y ι : Type}
    [AddCommGroup V] [AddCommGroup Y] [Module (ZMod q) V] [Module (ZMod q) Y]
    [Fintype V]

/-- A threshold at level k only depends on k. In particular the tests
do not need to know the functional in advance. -/
theorem first_level (hq : 3 ≤ q) (hn : finrank (ZMod q) V = n)
    (A : ι → V →ₗ[ZMod q] Y) (L : (ι → ι → ℝ) →ₗ[ℝ] ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (ht : loss (n+1)*s < |L (mean (read A) n (delta n))|) :
    ∃ l ≤ n, s < |L (mean (read A) l (delta l))| ∧
             s < |L (mean (read A) l (profile q l 0))| := by
  let P (k : ℕ) := loss (k+1)*s < |L (mean (read A) k (delta k))|
  have hex : ∃ k, P k := ⟨n,ht⟩
  let l := Nat.find hex
  have hl : l ≤ n := Nat.find_min' hex ht
  have hlarge : loss (l+1)*s < |L (mean (read A) l (delta l))| := Nat.find_spec hex
  refine ⟨l,hl,lt_of_le_of_lt (le_mul_of_one_le_left hs (loss_one _)) hlarge,?_⟩
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  obtain ⟨a,b,ha,hb,he⟩ := eliminate hp l 0 (delta l) (fun z _ => bounded hq l z)
  have regroup : mean (read A) l (delta l) = a • mean (read A) l (profile q l 0) +
      ∑ k ∈ range l, b k • mean (read A) k (delta k) := by
    rw [mean_eliminate (read A) (read_le A l) _ a b 0 he]
    ext i j
    simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun k hk => by
      rw [interchange hq hn A hl (mem_range.mp hk).le])
  have hsmall (k : ℕ) (hk : k ∈ range l) :
      |L (b k • mean (read A) k (delta k))| ≤ charge l * (loss l*s) := by
    have hkl : k < l := mem_range.mp hk
    rw [map_smul,smul_eq_mul,abs_mul]
    apply mul_le_mul (hb k hkl) _ (abs_nonneg _) (by unfold charge bound; positivity)
    exact le_trans (not_lt.mp (Nat.find_min hex hkl))
      (mul_le_mul_of_nonneg_right (loss_mono hkl) hs)
  by_contra! h
  apply hlarge.not_ge
  rw [regroup,map_add,map_smul,map_sum,smul_eq_mul,loss]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine (add_le_add (mul_le_mul ha h (abs_nonneg _) (by unfold bound; positivity))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hsmall))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  linarith only [mul_nonneg (zero_le_one.trans (loss_one l)) hs]

theorem choose_signal (hq : 3 ≤ q) (hn : finrank (ZMod q) V = n)
    (A : ι → V →ₗ[ZMod q] Y) [DecidableEq ι] (ha : Function.Injective A)
    (L : (ι → ι → ℝ) →ₗ[ℝ] ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (ht : loss (n+1)*s < |L (fun i j => if i = j then 1 else 0)|) :
    ∃ l ≤ n, s < |L (mean (read A) l (delta l))| ∧
             s < |L (mean (read A) l (profile q l 0))| := by
  rw [← top hq hn A ha] at ht
  exact first_level hq hn A L hs ht

end CondensedZenith.Fake
