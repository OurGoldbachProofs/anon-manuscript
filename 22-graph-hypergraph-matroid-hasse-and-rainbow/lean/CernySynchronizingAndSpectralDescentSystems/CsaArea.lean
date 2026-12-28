import CernySynchronizingAndSpectralDescentSystems.CsaCoverage
import CernySynchronizingAndSpectralDescentSystems.CsaCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

-- Defects and times are measured in billionths. The area is multiplied by eight.
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem geometric_cap (b B u G : K) (j : ℕ) (hu : 0 < u) (hb : u < b)
    (hB : b ≤ B) (h : (B-u)^(j+1) ≤ G*B^j) :
    b*(1-u/b)^(j+1) ≤ G := by
  have bp := hu.trans hb
  have bp' := bp.trans_le hB
  have hne : 0 ≤ 1-u/b := by
    rw [one_sub_div bp.ne']
    exact div_nonneg (sub_nonneg.mpr hb.le) bp.le
  have hf : 1-u/b ≤ 1-u/B := sub_le_sub_left (div_le_div_of_nonneg_left hu.le bp hB) _
  apply le_trans (mul_le_mul hB (pow_le_pow_left₀ hne hf (j+1))
    (pow_nonneg hne _) bp'.le)
  rw [one_sub_div bp'.ne',div_pow, ← mul_div_assoc,div_le_iff₀ (pow_pos bp' _),pow_succ B]
  linarith only [mul_le_mul_of_nonneg_left h bp'.le]

def areaStep (D E t X : K) : Prop :=
  D ≤ E ∧ 0 ≤ t ∧
  ∀ (j : ℕ) (u T : K), 1 ≤ j → 0 < u → E+u < billion →
    7*D+16*(E-D+u)+billion < 8*billion →
    (7*D+16*(E-D+u)+billion)^2+256*billion*t ≤ 128*billion*T →
    168000000 ≤ T → 2*T < D →
    (D-2*T)^2 ≤ X + 2*(D-2*T)*(j*t+(billion-D)*(1-u/(billion-D))^(j+1)) + 4*j*t^2

def validRow (a A u j l T G target B U r q : ℕ) : Prop :=
  a+B = billion ∧ U+u = B ∧ r+2*T = a ∧ q+9*a = 16*(A+u)+billion ∧
  1 ≤ j ∧ 0 < u ∧ A+u < billion ∧ q < 8*billion ∧ 168000000 ≤ T ∧ 0 < r ∧
  q^2 + 256*billion*l ≤ 128*billion*T ∧ U^(j+1) ≤ G*B^j ∧
  j*l+G ≤ r ∧ 8*target*billion+2*r*(j*l+G)+4*j*l^2 < r^2

theorem parabola_gap (r w p z m t X : K)
    (hr : 0 ≤ r) (hw : r ≤ w) (hp : p ≤ r) (hz : z ≤ p) (hm : m ≤ t)
    (area : w^2 ≤ X + 2*w*z + m) :
    r^2 ≤ X + 2*r*p + t := by
  have h0 : 0 ≤ w+r-2*p := by linarith only [hw,hp]
  linarith only [area,hm,mul_nonneg (sub_nonneg.mpr hw) h0,
    mul_le_mul_of_nonneg_left hz (hr.trans hw)]

set_option maxHeartbeats 1200000 in
theorem row_implication (D E t X : K)
    {a A u j l T G target B U r q : ℕ}
    (ok : validRow a A u j l T G target B U r q)
    (step : areaStep D E t X) (time : t ≤ l) (start : (a : K) ≤ D)
    (cost : X ≤ 8*(target : K)*billion) : (A : K) < E := by
  obtain ⟨b0,u0,r0,q0,hj,u1,a1,q1,t1,r1,ht,hg,hp,hs⟩ := ok
  obtain ⟨inc,tn,area⟩ := step
  by_contra! endD
  have hb : (a : K)+B = billion := by exact_mod_cast b0
  have hu : (U : K)+u = B := by exact_mod_cast u0
  have hr : (r : K)+2*T = a := by exact_mod_cast r0
  have hq : (q : K)+9*a = 16*(A+(u : K))+billion := by exact_mod_cast q0
  have hup : (0 : K) < u := by exact_mod_cast u1
  have hau : (A : K)+u < billion := by exact_mod_cast a1
  have hqu : (q : K) < 8*billion := by exact_mod_cast q1
  have hru : (0 : K) < r := by exact_mod_cast r1
  have htc : (q : K)^2 + 256*billion*l ≤ 128*billion*T := by exact_mod_cast ht
  have hgc : (U : K)^(j+1) ≤ G*(B : K)^j := by exact_mod_cast hg
  have hpc : (j : K)*l+G ≤ r := by exact_mod_cast hp
  have hsc : 8*(target : K)*billion+2*r*((j : K)*l+G)+4*j*(l : K)^2 < (r : K)^2 :=
    by exact_mod_cast hs
  let y := 7*D+16*(E-D+u)+billion
  have yq : y ≤ q := by unfold y; linarith only [start,endD,hq]
  have yn : 0 ≤ y := by
    unfold y
    linarith only [inc,hup,start,Nat.cast_nonneg (α := K) a,Nat.cast_nonneg (α := K) billion]
  have hy := pow_le_pow_left₀ yn yq 2
  have tt := mul_le_mul_of_nonneg_left time (Nat.cast_nonneg (α := K) billion)
  have bound := area j u T hj hup (by linarith only [endD,hau]) (yq.trans_lt hqu)
    (by change y^2+_ ≤ _; linarith only [hy,tt,htc]) (by exact_mod_cast t1)
    (by linarith only [hru,hr,start])
  have gec := geometric_cap (billion-D) B u G j hup
    (by linarith only [hau,endD,inc]) (by linarith only [hb,start])
    (by rw [show (B : K)-u = U by linarith only [hu]]; exact hgc)
  have tl := mul_le_mul_of_nonneg_left time (Nat.cast_nonneg (α := K) j)
  have tl2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tn time 2)
    (Nat.cast_nonneg (α := K) j)
  have result := parabola_gap (r : K) (D-2*T) (j*(l : K)+G) _ _ (4*j*(l : K)^2) X
    hru.le (by linarith only [hr,start]) hpc (add_le_add tl gec)
    (by linarith only [tl2]) bound
  linarith only [result,cost,hsc]

end CernySynchronizingAndSpectralDescentSystems
