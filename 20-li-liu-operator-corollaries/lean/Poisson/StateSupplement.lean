import Poisson.StateMixtures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Poisson.Events.Blend

/-- Evaluate a fixed lower bound after clearing the positive denominators. -/
abbrev checkBound (a b n p gain base price quadratic : ℕ) : Prop :=
  0 < b ∧ 0 < n ∧ b*10^9*(n^2*gain + n*base) + a*n*p*price < b*10^9*quadratic

theorem finerTwo :
    (0:ℕ) < 7575 ∧ (0:ℕ) < 12669654 ∧
    (35165+30671+34164 : ℕ) = 100000 ∧
    checkBound 4 9 100000 12669654 7575
      (35165*199342157 + 30671*274234962 + 34164*322074673)
      (35165*21132364998388 + 30671*21150991565721 + 34164*21150100816680)
      (35165*35165*119183260846 +
       2*30671*35165*119290820446 +
       30671*30671*119362494491 +
       2*34164*35165*119312460215 +
       2*34164*30671*119400514160 +
       34164*34164*119406781741) :=
  by decide +kernel
#print axioms finerTwo

theorem finerThree :
    (0:ℕ) < 3256 ∧ (0:ℕ) < 16701521 ∧
    (76645+23355 : ℕ) = 100000 ∧
    checkBound 3 5 100000 16701521 3256
      (76645*300179754706 + 23355*300173449026)
      (76645*20375384229962 + 23355*20374333344599)
      (76645*76645*504358402405 +
       2*23355*76645*504355550924 +
       23355*23355*504328863917) :=
  by decide +kernel
#print axioms finerThree

theorem finerFifth :
    (0:ℕ) < 7515 ∧ (0:ℕ) < 16701077 ∧
    (51362+48638 : ℕ) = 100000 ∧
    checkBound 6 13 100000 16701077 7515
      (51362*22335726 + 48638*19895930)
      (51362*20369349491803 + 48638*20363983593468)
      (51362*51362*157028384712 +
       2*48638*51362*157016274977 +
       48638*48638*156984035143) :=
  by decide +kernel
#print axioms finerFifth

end Poisson.Events.Blend
