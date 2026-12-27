import Mathlib
import DiagonalRamseyBookDescent.DrbLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem ticketOfBounds {n m e : ℕ} {p L M a h s c d D : ℝ}
    (hn : 0 < n) (he : m+1 = (n+1)*(e+1))
    (hp : 0 < p) (ha : 0 < a) (hh : 1 < h) (hs : 0 < s) (hM : 0 < M) (hc : 0 < c)
    (hl : L ≤ c*a^m*p^e) (hD : 1+(h^(n+1)-1)*p ≤ D)
    (hm : M*D^(n*(e+1)) ≤ d*(h^n-1)*s^m)
    (hs1 : (m:ℝ)*s ≤ (m+1:ℝ)+(h^n-1)*m*a*p)
    (hcost : c+d+(m:ℝ)*a*p < (m+1:ℝ)*p) :
    ticket n m e p L M a h s c d := by
  have dep := sub_nonneg.mpr (one_le_pow₀ hh.le (n := n+1))
  exact ⟨hn,he,hp,ha,hh,hs,hM,hc,hl,(mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hD _) hM.le).trans hm,hs1,hcost⟩

set_option exponentiation.threshold 4096
set_option maxHeartbeats 4000000

theorem endPrice :
    ticket 1024 2049 1 (4999/10000) (84691/1000000) (477828119/1000000000)
      (499858467559/500000000000) (51243/51200) (105082062193/62500000000)
      (302608105359/1000000000000) (487233143207/1000000000000) := by
  apply ticketOfBounds (D := 1682009510713/1000000000000)
  all_goals norm_num

theorem firstPrice :
    ticket 1024 1024 0 (5289/10000) (77752499513723161/250000000000000000)
      (221841/689000) (102381/102400) (25631/25600) (2298139232417/1000000000000)
      (47011918149/125000000000) (126638660843/500000000000) := by
  apply ticketOfBounds (D := 2299614938337/1000000000000)
  all_goals norm_num

theorem secondPrice :
    ticket 1024 1024 0 (7089/10000) (139397403601600361/250000000000000000)
      (28227/157000) (102393/102400) (51269/51200) (3107123677907/1000000000000)
      (598020854109/1000000000000) (160501998161/1000000000000) := by
  apply ticketOfBounds (D := 3110085010033/1000000000000)
  all_goals norm_num

def pageFactor : ℝ := 20000^1025 * 100000

theorem factorLarge : 20000 ≤ pageFactor := by
  unfold pageFactor
  norm_num

theorem factorAbsorb :
    100000 * pageFactor ≤ (1/20000:ℝ)^1025 * pageFactor^2 := by
  unfold pageFactor
  norm_num

theorem firstPage : LineProof (500000000/278836869) (1000/471) pageFactor := by
  have t : LineProof (250000000000000000/77749999513723161) (1000/689) 1 := by
    apply LineProof.seed <;> norm_num
  apply LineProof.lift (δ := 1/20000) (b := 689000/221841) t (by norm_num) firstPrice
  all_goals first | (norm_num; done) | (unfold pageFactor; norm_num)

theorem secondPage : LineProof (500000000/373356269) (1000/291) pageFactor := by
  have t : LineProof (250000000000000000/139394903601600361) (1000/471) pageFactor := by
    apply LineProof.relax firstPage <;> norm_num [pageFactor]
  apply LineProof.lift (δ := 1/20000) (b := 157000/28227) t (by unfold pageFactor; norm_num) secondPrice
  all_goals norm_num [pageFactor]

theorem finalPage :
    powerLine 1 (1000000/84681) (250000000000000000/139394903601600361) (pageFactor^2) := by
  have h := raisePage 1 (lineSound (.flip secondPage))
  norm_num at h ⊢
  exact h

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.ticketOfBounds
#print axioms DiagonalRamseyBookDescent.endPrice
#print axioms DiagonalRamseyBookDescent.firstPrice
#print axioms DiagonalRamseyBookDescent.secondPrice
#print axioms DiagonalRamseyBookDescent.factorLarge
#print axioms DiagonalRamseyBookDescent.factorAbsorb
#print axioms DiagonalRamseyBookDescent.firstPage
#print axioms DiagonalRamseyBookDescent.secondPage
#print axioms DiagonalRamseyBookDescent.finalPage
