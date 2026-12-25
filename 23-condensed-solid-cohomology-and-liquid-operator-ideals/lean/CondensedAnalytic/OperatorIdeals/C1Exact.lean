import CondensedAnalytic.OperatorIdeals.C1Geometry

/-! Optimal unrestricted output price of the symmetric weighted sign conflict. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price
variable {A B p q u z x y : ℝ}

def price (A B : ℝ) :=
  min (root (A*(A+B)) + root (B*(A+B))) (root ((A+B)^2) + root (2*B^2))

lemma tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3*a^2*(b-a) ≤ b^3-a^3 := by
  linarith only [mul_nonneg (sq_nonneg (b-a)) (by positivity : 0 ≤ b+2*a)]

lemma bridge {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hy : 0 < y) (hl : p < x) (hr : x < u)
    (hxy : x+y < p+q) (hxy' : x+y < u+z)
    (he : α*p^3+β*q^3 = α*u^3+β*z^3) :
    α*x^3+β*y^3 < α*p^3+β*q^3 := by
  have hx := hp.trans hl.le
  have h₁ : 3*y^2*(x-p) < q^3-y^3 :=
    (mul_lt_mul_of_pos_left (by linarith only [hxy]) (by positivity)).trans_le
      (tangent hy.le hq)
  have h₂ : 3*y^2*(x-u) < z^3-y^3 :=
    (mul_lt_mul_of_pos_left (by linarith only [hxy']) (by positivity)).trans_le
      (tangent hy.le hz)
  have h₃ : (u-p)*x^3 ≤ (u-x)*p^3+(x-p)*u^3 := by
    linarith only [mul_le_mul_of_nonneg_left (tangent hx hp) (sub_nonneg.mpr hr.le),
      mul_le_mul_of_nonneg_left (tangent hx hu) (sub_nonneg.mpr hl.le)]
  have h₄ : (u-p)*y^3 < (u-x)*q^3+(x-p)*z^3 := by
    linarith only [mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hr),
      mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hl)]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hl.trans hr).le)
  linarith only [mul_le_mul_of_nonneg_left h₃ hα,mul_lt_mul_of_pos_left h₄ hβ,
    congrArg (fun w => (x-p)*w) he]

lemma cost_barrier (hB : 0 < B) (hAB : B ≤ A)
    (hp : p^3 = A*(A+B)) (hq : q^3 = B*(A+B)) (hu : u^3 = (A+B)^2)
    (hz : z^3 = 2*B^2) (hpn : 0 ≤ p) (hqn : 0 ≤ q) (hun : 0 ≤ u) (hzn : 0 < z)
    (hx : q < x) (hy : 0 ≤ y) (ht : (A+B)^2 ≤ x^3+y^3)
    (hw : (A+B)*(A^2+B^2) ≤ (A-B)*x^3+(A+B)*y^3) (hd : 2*B^2 ≤ y^3) :
    min (p+q) (u+z) ≤ x+y := by
  by_contra! h
  have h₁ := h.trans_le (min_le_left ..)
  have h₂ := h.trans_le (min_le_right ..)
  have hA := hB.trans_le hAB
  rcases le_or_gt x p with e|e
  · have hf := pow_lt_pow_left₀ (show y < p+q-x by linarith) hy (by decide : 3 ≠ 0)
    have hg := mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hx.le)
    linarith only [hf, hp, hq, ht, mul_nonneg hg (add_nonneg hpn hqn)]
  have hz' : z ≤ y := (pow_le_pow_iff_left₀ hzn.le hy (by decide : 3 ≠ 0)).mp (hz.trans_le hd)
  have he : (A-B)*p^3+(A+B)*q^3 = (A-B)*u^3+(A+B)*z^3 := by
    rw [hp,hq,hu,hz]
    ring
  have hk := bridge (sub_nonneg.mpr hAB) (show 0 < A+B by positivity) hpn hqn hun hzn.le
    (hzn.trans_le hz') e (by linarith only [hz',h₂] : x < u) h₁ h₂ he
  rw [hp,hq] at hk
  linarith only [hk,hw]

variable {a b c d v : ℕ → ℝ}

lemma residual (ha : HasSum a (A^2)) (hb : HasSum b (A*B)) (hc : HasSum c (A*B))
    (hd : HasSum d (-(B^2))) (hv : ∀ i, 0 ≤ v i) (hs : Summable v)
    (hw : ∀ i, norm4 (a i) (b i) (c i) (d i) ≤ (v i)^3) (i : ℕ) :
    0 ≤ (∑' j, v j) - v i ∧
    norm4 (A^2-a i) (A*B-b i) (A*B-c i) (-(B^2)-d i) ≤ ((∑' j, v j) - v i)^3 := by
  let R := (∑' j, v j)-v i
  have hdrop : HasSum (omitAt v i) R := drop hs.hasSum i
  have h₀ (j) : 0 ≤ omitAt v i j := by unfold omitAt; split <;> simp [hv]
  have hR : 0 ≤ R := hdrop.nonneg h₀
  have he (j) : norm4 (omitAt a i j) (omitAt b i j) (omitAt c i j) (omitAt d i j) ≤
      R^2 * omitAt v i j := by
    have hle : omitAt v i j ≤ R :=
      (hdrop.summable.le_tsum j fun l _ => h₀ l).trans_eq hdrop.tsum_eq
    by_cases hj : j = i
    · simp [hj,omitAt,norm4]
    simp only [omitAt,ite_eq_right hj] at hle ⊢
    refine (hw j).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv j) hle _) (hv j)
  refine ⟨hR,?_⟩
  rw [pow_succ]
  exact four_sum (drop ha i) (drop hb i) (drop hc i) (drop hd i) he (hdrop.mul_left _)

lemma total (hB : 0 < B) (hAB : B ≤ A) :
    norm4 (A^2) (A*B) (A*B) (-(B^2)) = (A+B)^2 := by
  unfold norm4
  rw [abs_of_nonneg (sq_nonneg A),abs_of_nonneg (mul_nonneg (hB.trans_le hAB).le hB.le),
    abs_neg,abs_of_nonneg (sq_nonneg B)]
  ring

theorem series_lower (hB : 0 < B) (hAB : B ≤ A)
    (ha : HasSum a (A^2)) (hb : HasSum b (A*B)) (hc : HasSum c (A*B))
    (hd : HasSum d (-(B^2))) (hm : ∀ i, a i * d i = b i * c i)
    (hv : ∀ i, 0 ≤ v i) (hs : Summable v)
    (hw : ∀ i, norm4 (a i) (b i) (c i) (d i) ≤ (v i)^3) :
    price A B ≤ ∑' i, v i := by
  have hA := hB.trans_le hAB
  let p := root (A*(A+B))
  let q := root (B*(A+B))
  have hp : p^3 = A*(A+B) := root_cube (by positivity)
  have hq : q^3 = B*(A+B) := root_cube (by positivity)
  have hpn : 0 ≤ p := root_nn (by positivity)
  have hqn : 0 ≤ q := root_nn (by positivity)
  by_cases h : ∃ i, q < v i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hy,he⟩ := residual ha hb hc hd hv hs hw i
    have ht (r s : ℝ) : |r| ≤ |s|+|r-s| := by
      linarith only [abs_sub_abs_le_abs_sub r s,le_abs_self (|r|-|s|)]
    have hf : (A+B)^2 ≤ (v i)^3+((∑' j, v j)-v i)^3 := by
      rw [← total hB hAB]
      apply le_trans _ (add_le_add (hw i) he)
      unfold norm4
      linarith only [ht (A^2) (a i),ht (A*B) (b i),ht (A*B) (c i),ht (-(B^2)) (d i)]
    have hg := (affine hB hAB (hm i)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hw i) (sub_nonneg.mpr hAB))
        (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A+B)))
    have hh := cost_barrier hB hAB hp hq (root_cube (sq_nonneg (A+B)))
      (root_cube (show 0 ≤ 2*B^2 by positivity)) hpn hqn (root_nn (sq_nonneg _))
      (root_pos (by positivity)) hi hy hf hg ((distance hB hAB (hm i)).trans he)
    rwa [add_sub_cancel] at hh
  push Not at h
  have hz (i) : norm4 (a i) (b i) (c i) (d i) ≤ q^2 * v i := by
    apply (hw i).trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv i) (h i) _) (hv i)
  have hg := four_sum ha hb hc hd hz (hs.hasSum.mul_left _)
  rw [total hB hAB] at hg
  have hl : q ≤ p := root_mono (by positivity) (mul_le_mul_of_nonneg_right hAB (by positivity))
  have hq' : 0 < q := root_pos (by positivity)
  apply (min_le_left ..).trans
  change p+q ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < q^2)
  linarith only [hp,hq,hg,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hqn hl 2) hpn]

end CondensedAnalytic.OperatorIdeals.C1
