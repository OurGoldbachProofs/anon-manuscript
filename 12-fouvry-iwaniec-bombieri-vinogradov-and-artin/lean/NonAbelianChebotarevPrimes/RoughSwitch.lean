import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.RoughSwitch

def forwardBox (D S J : ℝ) : Prop :=
  5604/1000 < D ∧ D < 5605/1000 ∧
  4586/1000 < S ∧ S < 4587/1000 ∧
  368/1000 < J ∧ J < 370/1000

theorem weightRule (u v : ℕ) (hv : v ≤ 2) :
    2 ≤ u + (if u = 1 ∧ v = 2 then 1 else 0) + (if u + v ≤ 2 then 2 else 0) := by
  split <;> split <;> omega

theorem sieveMargin (D S J : ℝ) (h : forwardBox D S J) :
    277/1000 < D-S-2*J ∧ D-S-2*J < 283/1000 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  constructor <;> linarith

theorem shareBarrier (D S J : ℝ) (h : forwardBox D S J) :
    (2/3)*(D-S)-2*J < -(1/20) ∧ (1/3)*(D-S)-2*J < -(39/100) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  constructor <;> linarith

theorem sufficientShare (D S J c : ℝ) (h : forwardBox D S J)
    (hc : 3/4 ≤ c) : 1/50 < c*(D-S)-2*J := by
  obtain ⟨a,b,d,e,f,g⟩ := h
  have hp : 0 < D-S := by linarith
  linarith only [mul_le_mul_of_nonneg_right hc hp.le, a, e, g]

theorem switchCount (D S J c normal err lower loss reverse target : ℝ)
    (h : forwardBox D S J) (hc : 3/4 ≤ c)
    (hn : 0 < normal) (he : err ≤ normal/300)
    (positive : c*D*normal-err ≤ lower)
    (negative : loss ≤ c*S*normal+err)
    (switched : reverse ≤ 2*J*normal+err)
    (w : lower-loss-reverse ≤ target) : normal/100 < target := by
  have margin := mul_lt_mul_of_pos_right (sufficientShare D S J c h hc) hn
  linarith only [margin, he, positive, negative, switched, w]

theorem expandedLevel (D S J : ℝ) (h : forwardBox D S J) :
    1/50 < (2/3)*(D-S)-J/(57/100) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  linarith


def bracket (x l u : ℝ) : Prop := l ≤ 100000000*x ∧ 100000000*x ≤ u

theorem fromQuadrature (l₁ l₂ I K J : ℝ)
    (hl₁ : bracket l₁ 138629436 138629437)
    (hl₂ : bracket l₂ 223359222 223359223)
    (hi : bracket I 1487409 1489861)
    (hk : bracket K 1189946 1191870)
    (hj : bracket J 36905393 36930508) :
    forwardBox (4*l₁+4*I) (2*l₂+10*K) J := by
  obtain ⟨a,b⟩ := hl₁
  obtain ⟨c,d⟩ := hl₂
  obtain ⟨e,f⟩ := hi
  obtain ⟨g,h⟩ := hk
  obtain ⟨i,j⟩ := hj
  unfold forwardBox
  constructor
  · linarith only [a,e]
  constructor
  · linarith only [b,f]
  constructor
  · linarith only [c,g]
  constructor
  · linarith only [d,h]
  constructor
  · linarith only [i]
  · linarith only [j]

theorem threeFactors (u v : ℕ) (hv : v ≤ 2) :
    2 ≤ u + (if u+v ≤ 3 then 2 else 0) := by
  split <;> omega

theorem reserveWithoutSwitch (D S J c : ℝ) (h : forwardBox D S J)
    (hc : 0 < c) : c < c*(D-S) := by
  obtain ⟨a,b,d,e,f,g⟩ := h
  exact lt_mul_of_one_lt_right hc (by linarith only [a,e])

end NonAbelianChebotarevPrimes.RoughSwitch
