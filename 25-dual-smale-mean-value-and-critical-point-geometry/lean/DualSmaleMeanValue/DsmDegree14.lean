module
public import DualSmaleMeanValue.DsmMultiplicity
public import DualSmaleMeanValue.DsmSmall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

def sec14 (z : ℂ) : ℂ :=
  2002 - 3003*z + 3432*z^2 - 3003*z^3 + 2002*z^4 - 1001*z^5 + 364*z^6 - 91*z^7 + 14*z^8
       - 1*z^9

set_option maxHeartbeats 4000000 in
lemma link14 (z : ℂ) :
    715 * ((14:ℂ) * block 4 9 z) = sec14 z := by
  change 715 * ((14:ℂ) * block 4 (0+1+1+1+1+1+1+1+1+1) z) = _
  simp only [block_next,block_zero,sec14]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
lemma free14 (z : ℂ) (hz : ‖z‖ ≤ 1) : sec14 z ≠ 0 := by
  let A0 : ℂ := 2002 - 3003*z + 3432*z^2 - 3003*z^3 + 2002*z^4 - 1001*z^5 + 364*z^6 - 91*z^7 + 14*z^8
       - 1*z^9
  let B0 : ℂ := -1 + 14*z - 91*z^2 + 364*z^3 - 1001*z^4 + 2002*z^5 - 3003*z^6 + 3432*z^7 - 3003*z^8 + 2002*z^9
  let A1 : ℂ := 4008003 - 6011992*z + 6870773*z^2 - 6011642*z^3 + 4007003*z^4 - 2002000*z^5 + 725725*z^6
       - 178750*z^7 + 25025*z^8
  let B1 : ℂ := 25025 - 178750*z + 725725*z^2 - 2002000*z^3 + 4007003*z^4 - 6011642*z^5 + 6870773*z^6
       - 6011992*z^7 + 4008003*z^8
  let A2 : ℂ := 8031730898692 - 12045804376613*z + 13759958764097*z^2 - 12022289560463*z^3 + 7979902397467*z^4
       - 3936790332475*z^5 + 1368383441425*z^6 - 282990218225*z^7
  let B2 : ℂ := -282990218225 + 1368383441425*z - 3936790332475*z^2 + 7979902397467*z^3 - 12022289560463*z^4
       + 13759958764097*z^5 - 12045804376613*z^6 + 8031730898692*z^7
  let A3 : ℂ := 16074992400303285413 - 24042252483977087857*z + 27295940850102280083*z^2 - 23528315775941174107*z^3
       + 15142263692917023663*z^4 - 6917486544194851625*z^5 + 1891626018872314725*z^6
  let B3 : ℂ := 1891626018872314725 - 6917486544194851625*z + 15142263692917023663*z^2 - 23528315775941174107*z^3
       + 27295940850102280083*z^4 - 24042252483977087857*z^5 + 16074992400303285413*z^6
  let A4 : ℂ := 31727548505893454682310432 - 46489820580855746212965098*z + 51064776311811873054845037*z^2
       - 41549041818933716840475248*z^3 + 23877550715326903089401907*z^4 - 8182494421824638209444150*z^5
  let B4 : ℂ := -8182494421824638209444150 + 23877550715326903089401907*z - 41549041818933716840475248*z^2
       + 51064776311811873054845037*z^3 - 46489820580855746212965098*z^4 + 31727548505893454682310432*z^5
  let A5 : ℂ := 29228135722568109388351773275574 - 39801888551755849086881103064211*z + 39819159243766528073152822009984*z^2
       - 28006607093123837191380262793261*z^3 + 11731683647354905497630118826074*z^4
  let B5 : ℂ := 11731683647354905497630118826074 - 28006607093123837191380262793261*z + 39819159243766528073152822009984*z^2
       - 39801888551755849086881103064211*z^3 + 29228135722568109388351773275574*z^4
  let A6 : ℂ := 1807013905236650949530008695587238940 - 2104846760531516620321967586549072587*z + 1756691693351427046505339631897015520*z^2
       - 886643348759626482796801003704029573*z^3
  let B6 : ℂ := -886643348759626482796801003704029573 + 1756691693351427046505339631897015520*z - 2104846760531516620321967586549072587*z^2
       + 1807013905236650949530008695587238940*z^3
  let A7 : ℂ := 15422019443873642599779033737730130039903 - 13971148026431372460112311090184560942260*z
       + 8137351869276153571295671188785420913057*z^2
  let B7 : ℂ := 8137351869276153571295671188785420913057 - 13971148026431372460112311090184560942260*z
       + 15422019443873642599779033737730130039903*z^2
  let A8 : ℂ := 151849075028459464446592 - 90049342858107607721327*z
  let B8 : ℂ := -90049342858107607721327 + 151849075028459464446592*z
  have h9 : Good 1 1 := ⟨one_ne_zero, le_rfl⟩
  have h8 : Good A8 B8 := by
    apply descend hz h9 (a:=151849075028459464446592) (b:=-90049342858107607721327) (g:=14949257437821696085882807458500012903529773535)
    · norm_num
    · norm_num
    all_goals dsimp only [A8,B8]; push_cast; ring
  have h7 : Good A7 B7 := by
    apply descend hz h8 (a:=15422019443873642599779033737730130039903) (b:=8137351869276153571295671188785420913057) (g:=1130215566019346881972099447172852403256334132266597525480)
    · norm_num
    · norm_num
    all_goals dsimp only [A7,B7,A8,B8]; push_cast; ring
  have h6 : Good A6 B6 := by
    apply descend hz h7 (a:=1807013905236650949530008695587238940) (b:=-886643348759626482796801003704029573) (g:=160754746474124601635934753015657)
    · norm_num
    · norm_num
    all_goals dsimp only [A6,B6,A7,B7]; push_cast; ring
  have h5 : Good A5 B5 := by
    apply descend hz h6 (a:=29228135722568109388351773275574) (b:=11731683647354905497630118826074) (g:=396594356323668183528880400)
    · norm_num
    · norm_num
    all_goals dsimp only [A5,B5,A6,B6]; push_cast; ring
  have h4 : Good A4 B4 := by
    apply descend hz h5 (a:=31727548505893454682310432) (b:=-8182494421824638209444150) (g:=32149984800606570826)
    · norm_num
    · norm_num
    all_goals dsimp only [A4,B4,A5,B5]; push_cast; ring
  have h3 : Good A3 B3 := by
    apply descend hz h4 (a:=16074992400303285413) (b:=1891626018872314725) (g:=8031730898692)
    · norm_num
    · norm_num
    all_goals dsimp only [A3,B3,A4,B4]; push_cast; ring
  have h2 : Good A2 B2 := by
    apply descend hz h3 (a:=8031730898692) (b:=-282990218225) (g:=4008003)
    · norm_num
    · norm_num
    all_goals dsimp only [A2,B2,A3,B3]; push_cast; ring
  have h1 : Good A1 B1 := by
    apply descend hz h2 (a:=4008003) (b:=25025) (g:=2)
    · norm_num
    · norm_num
    all_goals dsimp only [A1,B1,A2,B2]; push_cast; ring
  have h0 : Good A0 B0 := by
    apply descend hz h1 (a:=2002) (b:=-1) (g:=1)
    · norm_num
    · norm_num
    all_goals dsimp only [A0,B0,A1,B1]; push_cast; ring
  exact h0.1

def edge14 (x : ℝ) : ℝ :=
  254100*x + 120120*x^2 + 50960*x^3 + 16016*x^4 + 183040*x^7 - 1281280*x^8 + 1025024*x^9

set_option maxHeartbeats 4000000 in
lemma norm14 (z : ℂ) (hz : ‖z‖ = 1) :
    ‖sec14 z‖^2 - 715^2 = edge14 (1-z.re) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hz]; norm_num
  have t : (z.re : ℂ) = (z+conj z)/2 := by rw [Complex.add_conj]; push_cast; ring
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← Complex.mul_conj, edge14]
  push_cast
  rw [t]
  simp only [sec14,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
  linear_combination (1*z^8*(conj z)^8 - 14*z^8*(conj z)^7 + 91*z^8*(conj z)^6 - 364*z^8*(conj z)^5 + 1001*z^8*(conj z)^4
       - 2002*z^8*(conj z)^3 + 3003*z^8*(conj z)^2 - 3432*z^8*(conj z) + 3003*z^8 - 14*z^7*(conj z)^8
       + 197*z^7*(conj z)^7 - 1288*z^7*(conj z)^6 + 5187*z^7*(conj z)^5 - 14378*z^7*(conj z)^4
       + 29029*z^7*(conj z)^3 - 44044*z^7*(conj z)^2 + 51051*z^7*(conj z) - 27456*z^7
       + 91*z^6*(conj z)^8 - 1288*z^6*(conj z)^7 + 8478*z^6*(conj z)^6 - 34412*z^6*(conj z)^5
       + 96278*z^6*(conj z)^4 - 196560*z^6*(conj z)^3 + 302302*z^6*(conj z)^2 - 284284*z^6*(conj z)
       + 76076*z^6 - 364*z^5*(conj z)^8 + 5187*z^5*(conj z)^7 - 34412*z^5*(conj z)^6
       + 140974*z^5*(conj z)^5 - 398776*z^5*(conj z)^4 + 825006*z^5*(conj z)^3 - 1121484*z^5*(conj z)^2
       + 682682*z^5*(conj z) + 90090*z^5 + 1001*z^4*(conj z)^8 - 14378*z^4*(conj z)^7
       + 96278*z^4*(conj z)^6 - 398776*z^4*(conj z)^5 + 1142975*z^4*(conj z)^4 - 2150526*z^4*(conj z)^3
       + 2093273*z^4*(conj z)^2 - 154518*z^4*(conj z) - 1140139*z^4 - 2002*z^3*(conj z)^8
       + 29029*z^3*(conj z)^7 - 196560*z^3*(conj z)^6 + 825006*z^3*(conj z)^5 - 2150526*z^3*(conj z)^4
       + 2978809*z^3*(conj z)^3 - 825202*z^3*(conj z)^2 - 3107923*z^3*(conj z) + 3403036*z^3
       + 3003*z^2*(conj z)^8 - 44044*z^2*(conj z)^7 + 302302*z^2*(conj z)^6 - 1121484*z^2*(conj z)^5
       + 2093273*z^2*(conj z)^4 - 825202*z^2*(conj z)^3 - 4099262*z^2*(conj z)^2 + 8007622*z^2*(conj z)
       - 5561374*z^2 - 3432*z*(conj z)^8 + 51051*z*(conj z)^7 - 284284*z*(conj z)^6 + 682682*z*(conj z)^5
       - 154518*z*(conj z)^4 - 3107923*z*(conj z)^3 + 8007622*z*(conj z)^2 - 9527828*z*(conj z)
       + 5528236*z + 3003*(conj z)^8 - 27456*(conj z)^7 + 76076*(conj z)^6 + 90090*(conj z)^5
       - 1140139*(conj z)^4 + 3403036*(conj z)^3 - 5561374*(conj z)^2 + 5528236*(conj z)
       - 3128799)*h

set_option maxHeartbeats 3000000 in
lemma pos14 (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : 0 < edge14 x := by
  by_cases hu0 : x ≤ 1
  · have hv : 0 ≤ (1-x) := by linarith
    have eq : edge14 x = (
            130099200*x*(1-x)^8 + 1102295040*x^2*(1-x)^7 + 4099379200*x^3*(1-x)^6 + 8741834752*x^4*(1-x)^5
             + 11691868160*x^5*(1-x)^4 + 10041937920*x^6*(1-x)^3 + 5501399040*x^7*(1-x)^2 + 1200271360*x^8*(1-x)
             + 188405760*x^9) / 512 := by
      unfold edge14
      ring
    rw [eq]
    positivity
  have hu1 := hx2
  have hv : 0 ≤ (2-x) := by linarith
  have ht : 0 < (x-1) := by linarith
  have eq : edge14 x = (
            188405760*(2-x)^9 + 2191032320*(x-1)*(2-x)^8 + 13427486720*(x-1)^2*(2-x)^7 + 59155927040*(x-1)^3*(2-x)^6
             + 195410575360*(x-1)^4*(2-x)^5 + 461400403968*(x-1)^5*(2-x)^4 + 737895911424*(x-1)^6*(2-x)^3
             + 753201917952*(x-1)^7*(2-x)^2 + 442107897856*(x-1)^8*(2-x) + 113605808128*(x-1)^9) / 512 := by
    unfold edge14
    ring
  rw [eq]
  positivity

theorem nearest_mult_14 {P : ℂ[X]} (h : Normal P 14) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : 4 ≤ rootMultiplicity z P.derivative) : Sharp P 14 := by
  apply repeated_test (n:=9) h (by decide) (by decide) hz hm hk
  intro w hw he
  have hd : Differentiable ℂ sec14 := by unfold sec14; fun_prop
  have hb (u : ℂ) (hu : ‖u‖ = 1) (hne : u ≠ 1) : 715 < ‖sec14 u‖ := by
    have hpos := pos14 (1-u.re) (sub_pos.mpr (unit_re hu.le hne))
      (by linarith [(neg_le_abs u.re).trans (abs_re_le_norm u)])
    rw [← norm14 u hu] at hpos
    nlinarith [norm_nonneg (sec14 u)]
  have hone : ‖sec14 1‖ = 715 := by norm_num [sec14]
  have he' := annular_test (by norm_num) hd free14 hb hone w hw he
  rw [← link14,norm_mul,Complex.norm_ofNat] at he'
  norm_num at he' ⊢
  linarith

#print axioms link14
#print axioms free14
#print axioms norm14
#print axioms pos14
#print axioms nearest_mult_14

end DualSmaleMeanValue
