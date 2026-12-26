import CondensedApex.LowerWitness

/-! A continuous four-term compression estimate with unequal weights. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower

def capRoot : ℝ := 765/100
def tailPoly (d : ℝ) : ℝ := d*((d-88/100)/2)^2
def goodLine (d q : ℝ) : Prop :=
    0 ≤ q ∧ q ≤ 2 ∧ q^3 + tailPoly d ≤ 10 ∧
    (capRoot-d-q)^3 + q^3 + tailPoly d < 63/2

lemma lineWest {d : ℝ} (ha : 76/25 ≤ d) (hb : d ≤ 18/5) :
    goodLine d (1373/350 - 19/28*d) := by
  obtain ⟨u0,u1,u2,u3⟩ := segment ha hb
  unfold goodLine tailPoly capRoot
  refine ⟨by linarith only [ha,hb],by linarith only [ha,hb],?_,?_⟩
  · linear_combination (2411/21952) * u0 +
      (94377/10976) * u1 +
      (7051/784) * u2 +
      (1557/2744) * u3
  · apply lt_of_le_of_lt (b := 31) _ (by norm_num)
    linear_combination (222413/175616) * u0 +
      (6203157/175616) * u1 +
      (10088999/175616) * u2 +
      (4125055/175616) * u3

lemma lineEast {d : ℝ} (ha : 18/5 ≤ d) (hb : d ≤ 39/10) :
    goodLine d (172/25 - 3/2*d) := by
  obtain ⟨u0,u1,u2,u3⟩ := segment ha hb
  unfold goodLine tailPoly capRoot
  refine ⟨by linarith only [ha,hb],by linarith only [ha,hb],?_,?_⟩
  · linear_combination (1384/375) * u0 +
      (51346/1125) * u1 +
      (88597/2250) * u2 +
      (4961/9000) * u3
  · apply lt_of_le_of_lt (b := 31) _ (by norm_num)
    linear_combination (825011/5400) * u0 +
      (28712/75) * u1 +
      (4681/18) * u2 +
      (178247/5400) * u3


lemma twoUpper {d q p v : ℝ} (hp : 2 ≤ p) (hq : 0 ≤ q) (hs : p+q+d ≤ capRoot)
    (hd : 304/100 ≤ d) (hu : d ≤ 39/10) (hv : v ≤ tailPoly d)
    (hz : 10 ≤ q^3+v) : p^3+q^3+v < 63/2 := by
  obtain ⟨l,hl⟩ : ∃ l, goodLine d l := by
    rcases le_total d (18/5) with h|h
    · exact ⟨_,lineWest (by linarith) h⟩
    · exact ⟨_,lineEast h hu⟩
  obtain ⟨hl,hm,hsq,H⟩ := hl
  have lo : l ≤ q := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    (by linarith only [hz,hv,hsq])
  have he : p^3+q^3 ≤ l^3+(p+q-l)^3 := by
    rcases le_total q p with h|h
    · rw [add_comm (p^3)]
      exact shift_cube hl lo h (by ring)
    · exact shift_cube hl (hm.trans hp) h (by ring)
  linarith only [he,pow_le_pow_left₀ (show 0 ≤ p+q-l by linarith only [hp,hm,hq])
    (show p+q-l ≤ capRoot-d-l by linarith only [hs]) 3,hv,H]

lemma farUpper {d q p v : ℝ} (hp : 2 ≤ p) (hq : 0 ≤ q) (hs : p+q+d ≤ capRoot)
    (hd : 39/10 ≤ d) (hv : v ≤ d*q^2) (hz : 10 ≤ q^3+v) :
    p^3+q^3+v < 63/2 := by
  unfold capRoot at hs
  have h : q^3+v ≤ q^2*(565/100) := by
    linarith only [hv,mul_le_mul_of_nonneg_right
      (show d+q ≤ 565/100 by linarith only [hs,hp]) (sq_nonneg q)]
  have hl : 133/100 ≤ q := by
    by_contra! he
    linarith only [h,hz,pow_le_pow_left₀ hq he.le 2]
  linarith only [h,pow_le_pow_left₀ hq (show q ≤ 175/100 by linarith only [hp,hs,hd]) 2,
    pow_le_pow_left₀ (show 0 ≤ p by linarith only [hp])
      (show p ≤ 242/100 by linarith only [hs,hd,hl]) 3]

lemma spanLower {x t v : ℝ} (hx : 0 ≤ x) (ht : 88/100 ≤ t)
    (hv : v ≤ x^2*t) (hw : 23/10 ≤ x^3+v) : 304/100 ≤ 2*x+t := by
  by_contra! hs
  have hi : x ≤ 108/100 := by linarith only [ht,hs]
  have h := mul_nonneg (sub_nonneg.mpr hi)
    (show 0 ≤ 304/100*(108/100+x) - ((108/100)^2+108/100*x+x^2) by
      linarith only [hx,pow_le_pow_left₀ hx hi 2])
  linarith only [h,hv,hw,mul_le_mul_of_nonneg_right hs.le (sq_nonneg x)]

/-- The rank-one and rank-three distances force a short tail.
No partition into grid boxes is needed. -/
theorem shortTail {p q r x t v : ℝ} (hx : 0 ≤ x) (hp : q ≤ p) (hq : r ≤ q)
    (hr : x ≤ r) (hs : p+q+r+x+t ≤ capRoot) (hv : v ≤ x^2*t)
    (hw : 23/10 ≤ x^3+v) (hz : 10 ≤ q^3+r^3+x^3+v)
    (hm : 63/2 ≤ p^3+q^3+r^3+x^3+v) : t < 88/100 := by
  by_contra! ht
  have hn := hx.trans hr
  have hq' := hn.trans hq
  have hp' := hq'.trans hp
  have hp₂ : 2 ≤ p := by
    by_contra! bad
    unfold capRoot at hs
    linarith only [hs,hm,hv,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp' bad.le 2) hp',
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq' (hp.trans bad.le) 2) hq',
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (hq.trans (hp.trans bad.le)) 2) hn,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (hr.trans (hq.trans (hp.trans bad.le))) 2) hx,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (hr.trans (hq.trans (hp.trans bad.le))) 2)
        (show 0 ≤ t by linarith only [ht])]
  let d := 2*x+t
  let b := q+r-x
  let u := 2*x^3+v
  have hd : 304/100 ≤ d := spanLower hx ht hv hw
  have hdn : 0 ≤ d := by linarith only [hd]
  have hb : x ≤ b := by unfold b; linarith only [hr,hq]
  have hv₁ : u ≤ d*x^2 := by unfold u d; linarith only [hv]
  have hsum : p+b+d ≤ capRoot := by unfold b d; linarith only [hs]
  have ha : r^3+q^3 ≤ x^3+b^3 := shift_cube hx hr hq (by unfold b; ring)
  have hz' : 10 ≤ b^3+u := by unfold u; linarith only [ha,hz]
  have hmax : p^3+b^3+u < 63/2 := by
    rcases le_total d (39/10) with h|h
    · apply twoUpper hp₂ (hx.trans hb) hsum hd h _ hz'
      exact hv₁.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx (by unfold d; linarith only [ht]) 2) hdn)
    exact farUpper hp₂ (hx.trans hb) hsum h
      (hv₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hb 2) hdn)) hz'
  unfold u at hmax
  linarith only [hm,ha,hmax]

end CondensedZenith.Anisotropic
