import CondensedAnalytic.LiquidTheory.SignConflict

/-! A strict constant-one obstruction for the p=q=1/2 input
and r=1/3 output. The argument allows countably many atoms,
with an arbitrary amount of cancellation. -/
noncomputable section
namespace CondensedAnalytic.LiquidTheory.Price
variable {a b c d x y z t : ℝ}
open Filter Finset
open scoped Topology

lemma cubic_barrier {w : ℝ} (hx : 22/5 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 43/5)
    (hw : w ≤ x^3) (hw' : w ≤ 169 + y^3) (h₁ : 169 ≤ w + y^3)
    (h₂ : 1261 ≤ 5*w + 13*y^3) : False := by
  have he : y^3 ≤ (43/5-x)^3 := pow_le_pow_left₀ hy (by linarith) _
  have hu : 71/25 < y := by
    by_contra! h'
    linarith [pow_le_pow_left₀ hy h' 3]
  have hv : x < 144/25 := by linarith
  have hl : 49/10 < x := by
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h')]
  have h₃ := mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hv.le)
  have h₄ := mul_nonneg h₃ (show 0 ≤ x+49/10+144/25 by linarith)
  have h₅ := mul_nonneg h₃ (show 0 ≤ (43/5-x)+71/25+37/10 by linarith)
  linarith

def norm4 (a b c d : ℝ) := |a|+|b|+|c|+|d|

lemma centered (x y z t : ℝ) :
    169 ≤ norm4 x y z t + norm4 (81-x) (36-y) (36-z) (-16-t) ∧
    norm4 x y z t ≤ 169 + norm4 (81-x) (36-y) (36-z) (-16-t) := by
  have ht (a u : ℝ) : |(|a| - |u|)| ≤ |a-u| := abs_abs_sub_abs_le_abs_sub a u
  have ha := abs_le.mp (ht 81 x)
  have hb := abs_le.mp (ht 36 y)
  have hc := abs_le.mp (ht 36 z)
  have hd := abs_le.mp (ht (-16) t)
  norm_num at ha hb hc hd
  unfold norm4
  constructor <;> linarith

variable {A B C D v : ℕ → ℝ}

lemma four_sum (ha : HasSum A a) (hb : HasSum B b) (hc : HasSum C c) (hd : HasSum D d)
    (h : ∀ i, norm4 (A i) (B i) (C i) (D i) ≤ v i) (hv : HasSum v x) :
    norm4 a b c d ≤ x := by
  have he : Tendsto (fun s : Finset ℕ =>
      norm4 (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) (∑ i ∈ s, D i)) atTop
      (𝓝 (norm4 a b c d)) := ((((show Tendsto _ _ _ from ha).abs.add
        (show Tendsto _ _ _ from hb).abs).add
        (show Tendsto _ _ _ from hc).abs).add (show Tendsto _ _ _ from hd).abs)
  refine le_of_tendsto_of_tendsto he hv (Eventually.of_forall fun s => ?_)
  refine le_trans ?_ (sum_le_sum fun i _ => h i)
  simp only [norm4,sum_add_distrib]
  exact add_le_add (add_le_add (add_le_add (abs_sum_le_sum_abs _ _)
    (abs_sum_le_sum_abs _ _)) (abs_sum_le_sum_abs _ _)) (abs_sum_le_sum_abs _ _)

def omitAt (v : ℕ → ℝ) (i j : ℕ) := if j=i then 0 else v j

lemma drop (ha : HasSum A a) (i : ℕ) : HasSum (omitAt A i) (a-A i) := by
  have h : HasSum (fun j => if j=i then A i else 0) (A i) :=
    by simpa using hasSum_ite_eq i (A i)
  exact (ha.sub h).congr_fun fun j => by by_cases hj : j = i <;> simp [omitAt,hj]

theorem lower (ha : HasSum A 81) (hb : HasSum B 36) (hc : HasSum C 36) (hd : HasSum D (-16))
    (h : ∀ i, A i * D i = B i * C i) (hv : ∀ i, 0 ≤ v i) (hs : Summable v)
    (hw : ∀ i, norm4 (A i) (B i) (C i) (D i) ≤ (v i)^3) :
    43/5 < ∑' i, v i := by
  by_contra! hh
  have hbig : ∃ i, 22/5 < v i := by
    by_contra! he
    have hz (i) : norm4 (A i) (B i) (C i) (D i) ≤ (22/5)^2 * v i := by
      refine (hw i).trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv i) (he i) _) (hv i)
    have hg := four_sum ha hb hc hd hz (hs.hasSum.mul_left _)
    norm_num [norm4] at hg
    linarith
  obtain ⟨i,hi⟩ := hbig
  let R := (∑' i, v i)-v i
  have hdrop : HasSum (omitAt v i) R := drop hs.hasSum i
  have h₀ (j) : 0 ≤ omitAt v i j := by unfold omitAt; split <;> simp [hv]
  have hR : 0 ≤ R := hdrop.nonneg h₀
  have he (j) : norm4 (omitAt A i j) (omitAt B i j) (omitAt C i j) (omitAt D i j) ≤
      R^2 * omitAt v i j := by
    have hle : omitAt v i j ≤ R :=
      (hdrop.summable.le_tsum j fun l _ => h₀ l).trans_eq hdrop.tsum_eq
    by_cases hj : j = i
    · simp [hj,omitAt,norm4]
    simp only [omitAt,ite_eq_right hj] at hle ⊢
    refine (hw j).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv j) hle _) (hv j)
  have he' := four_sum (drop ha i) (drop hb i) (drop hc i) (drop hd i) he (hdrop.mul_left _)
  rw [← pow_succ,show 2+1=(3:ℕ) from rfl] at he'
  obtain ⟨h₁,h₂⟩ := centered (A i) (B i) (C i) (D i)
  have h₃ : 1261 ≤ 5 * norm4 (A i) (B i) (C i) (D i) +
      13 * norm4 (81-A i) (36-B i) (36-C i) (-16-D i) := obstruction _ _ _ _ (h i)
  exact cubic_barrier hi.le hR (by unfold R; linarith) (hw i) (by linarith)
    (by linarith) (by linarith)

end CondensedAnalytic.LiquidTheory.Price
