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

def sec16 (z : ℂ) : ℂ :=
  8008 - 11440*z + 12870*z^2 - 11440*z^3 + 8008*z^4 - 4368*z^5 + 1820*z^6 - 560*z^7 + 120*z^8
       - 16*z^9 + 1*z^10

set_option maxHeartbeats 4000000 in
lemma link16 (z : ℂ) :
    3003 * ((16:ℂ) * block 5 10 z) = sec16 z := by
  change 3003 * ((16:ℂ) * block 5 (0+1+1+1+1+1+1+1+1+1+1) z) = _
  simp only [block_next,block_zero,sec16]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
lemma free16 (z : ℂ) (hz : ‖z‖ ≤ 1) : sec16 z ≠ 0 := by
  let A0 : ℂ := 8008 - 11440*z + 12870*z^2 - 11440*z^3 + 8008*z^4 - 4368*z^5 + 1820*z^6 - 560*z^7 + 120*z^8
       - 16*z^9 + 1*z^10
  let B0 : ℂ := 1 - 16*z + 120*z^2 - 560*z^3 + 1820*z^4 - 4368*z^5 + 8008*z^6 - 11440*z^7 + 12870*z^8
       - 11440*z^9 + 8008*z^10
  let A1 : ℂ := 3772239 - 5388912*z + 6062520*z^2 - 5388880*z^3 + 3772132*z^4 - 2057328*z^5 + 856856*z^6
       - 263120*z^7 + 55770*z^8 - 6864*z^9
  let B1 : ℂ := -6864 + 55770*z - 263120*z^2 + 856856*z^3 - 2057328*z^4 + 3772132*z^5 - 5388880*z^6 + 6062520*z^7
       - 5388912*z^8 + 3772239*z^9
  let A2 : ℂ := 4743246652875 - 6775960402896*z + 7622489442200*z^2 - 6774087280912*z^3 + 4738420648052*z^4
       - 2578280334448*z^5 + 1065092116088*z^6 - 316979462800*z^7 + 57796092354*z^8
  let B2 : ℂ := 57796092354 - 316979462800*z + 1065092116088*z^2 - 2578280334448*z^3 + 4738420648052*z^4
       - 6774087280912*z^5 + 7622489442200*z^6 - 6775960402896*z^7 + 4743246652875*z^8
  let A3 : ℂ := 5963314737406219131 - 8515295909602673200*z + 9568266849206329832*z^2 - 8478294268508621872*z^3
       + 5885532619062451628*z^4 - 3138163778181145168*z^5 + 1222468807217457800*z^6
       - 294755380749573744*z^7
  let B3 : ℂ := -294755380749573744 + 1222468807217457800*z - 3138163778181145168*z^2 + 5885532619062451628*z^3
       - 8478294268508621872*z^4 + 9568266849206329832*z^5 - 8515295909602673200*z^6
       + 5963314737406219131*z^7
  let A4 : ℂ := 22436683891222622365232001 - 31888955406834520640407568*z + 35503274547186704313044536*z^2
       - 30880079610760878287837264*z^3 + 20617688432728035635984452*z^4 - 10052329974620138246014064*z^5
       + 3023269070250697333433368*z^6
  let B4 : ℂ := 3023269070250697333433368 - 10052329974620138246014064*z + 20617688432728035635984452*z^2
       - 30880079610760878287837264*z^3 + 35503274547186704313044536*z^4 - 31888955406834520640407568*z^5
       + 22436683891222622365232001*z^6
  let A5 : ℂ := 248652628577423204870736470704601 - 344653038095152971670771228085008*z + 369379930816371445585958027288600*z^2
       - 301587869290841323402947632639056*z^3 + 178721041104848068315602729194852*z^4
       - 64963227567069960543794435121520*z^5
  let B5 : ℂ := -64963227567069960543794435121520 + 178721041104848068315602729194852*z - 301587869290841323402947632639056*z^2
       + 369379930816371445585958027288600*z^3 - 344653038095152971670771228085008*z^4
       + 248652628577423204870736470704601*z^5
  let A6 : ℂ := 233416071651494451431340147362041147891 - 300192587867717967160028705838968011888*z + 292763930337298718932023231294919036680*z^2
       - 206619838171884186312517402257645875696*z^3 + 89341037992058165891873253494436436172*z^4
  let B6 : ℂ := 89341037992058165891873253494436436172 - 206619838171884186312517402257645875696*z + 292763930337298718932023231294919036680*z^2
       - 300192587867717967160028705838968011888*z^3 + 233416071651494451431340147362041147891*z^4
  let A7 : ℂ := 62337622974612385713191445087415116246862699 - 69186404184585413043588526351426357598243632*z
       + 56544711067983682537843729338082537028873640*z^2 - 28699842126755768635840420353887678643034800*z^3
  let B7 : ℂ := -28699842126755768635840420353887678643034800 + 56544711067983682537843729338082537028873640*z
       - 69186404184585413043588526351426357598243632*z^2 + 62337622974612385713191445087415116246862699*z^3
  let A8 : ℂ := 1009191038249839129885836256619178328425344110447 - 886529060198550225650323606619120906180756371696*z
       + 507256614751481706181478790890864305502454147720*z^2
  let B8 : ℂ := 507256614751481706181478790890864305502454147720 - 886529060198550225650323606619120906180756371696*z
       + 1009191038249839129885836256619178328425344110447*z^2
  let A9 : ℂ := 1374182707652466919890647579 - 803359682047118764222747952*z
  let B9 : ℂ := -803359682047118764222747952 + 1374182707652466919890647579*z
  have h10 : Good 1 1 := ⟨one_ne_zero, le_rfl⟩
  have h9 : Good A9 B9 := by
    apply descend hz h10 (a:=1374182707652466919890647579) (b:=-803359682047118764222747952) (g:=1242991335272217610945617828026399990949972005858366937)
    · norm_num
    · norm_num
    all_goals dsimp only [A9,B9]; push_cast; ring
  have h8 : Good A8 B8 := by
    apply descend hz h9 (a:=1009191038249839129885836256619178328425344110447) (b:=507256614751481706181478790890864305502454147720) (g:=553898163785621636965697223119392036125017174197975687373955809102771)
    · norm_num
    · norm_num
    all_goals dsimp only [A8,B8,A9,B9]; push_cast; ring
  have h7 : Good A7 B7 := by
    apply descend hz h8 (a:=62337622974612385713191445087415116246862699) (b:=-28699842126755768635840420353887678643034800) (g:=3034408931469427868607421915706534922583)
    · norm_num
    · norm_num
    all_goals dsimp only [A7,B7,A8,B8]; push_cast; ring
  have h6 : Good A6 B6 := by
    apply descend hz h7 (a:=233416071651494451431340147362041147891) (b:=89341037992058165891873253494436436172) (g:=745957885732269614612209412113803)
    · norm_num
    · norm_num
    all_goals dsimp only [A6,B6,A7,B7]; push_cast; ring
  have h5 : Good A5 B5 := by
    apply descend hz h6 (a:=248652628577423204870736470704601) (b:=-64963227567069960543794435121520) (g:=246803522803448846017552011)
    · norm_num
    · norm_num
    all_goals dsimp only [A5,B5,A6,B6]; push_cast; ring
  have h4 : Good A4 B4 := by
    apply descend hz h5 (a:=22436683891222622365232001) (b:=3023269070250697333433368) (g:=1987771579135406377)
    · norm_num
    · norm_num
    all_goals dsimp only [A4,B4,A5,B5]; push_cast; ring
  have h3 : Good A3 B3 := by
    apply descend hz h4 (a:=5963314737406219131) (b:=-294755380749573744) (g:=1581082217625)
    · norm_num
    · norm_num
    all_goals dsimp only [A3,B3,A4,B4]; push_cast; ring
  have h2 : Good A2 B2 := by
    apply descend hz h3 (a:=4743246652875) (b:=57796092354) (g:=3772239)
    · norm_num
    · norm_num
    all_goals dsimp only [A2,B2,A3,B3]; push_cast; ring
  have h1 : Good A1 B1 := by
    apply descend hz h2 (a:=3772239) (b:=-6864) (g:=3)
    · norm_num
    · norm_num
    all_goals dsimp only [A1,B1,A2,B2]; push_cast; ring
  have h0 : Good A0 B0 := by
    apply descend hz h1 (a:=8008) (b:=1) (g:=17)
    · norm_num
    · norm_num
    all_goals dsimp only [A0,B0,A1,B1]; push_cast; ring
  exact h0.1

def edge16 (x : ℝ) : ℝ :=
  4580576*x + 2265120*x^2 + 1064448*x^3 + 448448*x^4 + 139776*x^5 + 1537536*x^8 - 10543104*x^9
       + 8200192*x^10

set_option maxHeartbeats 4000000 in
lemma norm16 (z : ℂ) (hz : ‖z‖ = 1) :
    ‖sec16 z‖^2 - 3003^2 = edge16 (1-z.re) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hz]; norm_num
  have t : (z.re : ℂ) = (z+conj z)/2 := by rw [Complex.add_conj]; push_cast; ring
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← Complex.mul_conj, edge16]
  push_cast
  rw [t]
  simp only [sec16,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
  linear_combination (1*z^9*(conj z)^9 - 16*z^9*(conj z)^8 + 120*z^9*(conj z)^7 - 560*z^9*(conj z)^6 + 1820*z^9*(conj z)^5
       - 4368*z^9*(conj z)^4 + 8008*z^9*(conj z)^3 - 11440*z^9*(conj z)^2 + 12870*z^9*(conj z)
       - 11440*z^9 - 16*z^8*(conj z)^9 + 257*z^8*(conj z)^8 - 1936*z^8*(conj z)^7 + 9080*z^8*(conj z)^6
       - 29680*z^8*(conj z)^5 + 71708*z^8*(conj z)^4 - 132496*z^8*(conj z)^3 + 191048*z^8*(conj z)^2
       - 217360*z^8*(conj z) + 115830*z^8 + 120*z^7*(conj z)^9 - 1936*z^7*(conj z)^8
       + 14657*z^7*(conj z)^7 - 69136*z^7*(conj z)^6 + 227480*z^7*(conj z)^5 - 553840*z^7*(conj z)^4
       + 1032668*z^7*(conj z)^3 - 1505296*z^7*(conj z)^2 + 1375088*z^7*(conj z) - 334048*z^7
       - 560*z^6*(conj z)^9 + 9080*z^6*(conj z)^8 - 69136*z^6*(conj z)^7 + 328257*z^6*(conj z)^6
       - 1088336*z^6*(conj z)^5 + 2673560*z^6*(conj z)^4 - 5038320*z^6*(conj z)^3 + 6478108*z^6*(conj z)^2
       - 3688048*z^6*(conj z) - 832832*z^6 + 1820*z^5*(conj z)^9 - 29680*z^5*(conj z)^8
       + 227480*z^5*(conj z)^7 - 1088336*z^5*(conj z)^6 + 3640657*z^5*(conj z)^5 - 9038096*z^5*(conj z)^4
       + 15566440*z^5*(conj z)^3 - 14135408*z^5*(conj z)^2 - 248612*z^5*(conj z) + 9220848*z^5
       - 4368*z^4*(conj z)^9 + 71708*z^4*(conj z)^8 - 553840*z^4*(conj z)^7 + 2673560*z^4*(conj z)^6
       - 9038096*z^4*(conj z)^5 + 20702065*z^4*(conj z)^4 - 26431472*z^4*(conj z)^3 + 5236120*z^4*(conj z)^2
       + 30837520*z^4*(conj z) - 32729060*z^4 + 8008*z^3*(conj z)^9 - 132496*z^3*(conj z)^8
       + 1032668*z^3*(conj z)^7 - 5038320*z^3*(conj z)^6 + 15566440*z^3*(conj z)^5 - 26431472*z^3*(conj z)^4
       + 9454829*z^3*(conj z)^3 + 50605488*z^3*(conj z)^2 - 97826840*z^3*(conj z) + 68016480*z^3
       - 11440*z^2*(conj z)^9 + 191048*z^2*(conj z)^8 - 1505296*z^2*(conj z)^7 + 6478108*z^2*(conj z)^6
       - 14135408*z^2*(conj z)^5 + 5236120*z^2*(conj z)^4 + 50605488*z^2*(conj z)^3 - 134506131*z^2*(conj z)^2
       + 160953648*z^2*(conj z) - 92549256*z^2 + 12870*z*(conj z)^9 - 217360*z*(conj z)^8
       + 1375088*z*(conj z)^7 - 3688048*z*(conj z)^6 - 248612*z*(conj z)^5 + 30837520*z*(conj z)^4
       - 97826840*z*(conj z)^3 + 160953648*z*(conj z)^2 - 157263255*z*(conj z) + 84505968*z
       - 11440*(conj z)^9 + 115830*(conj z)^8 - 334048*(conj z)^7 - 832832*(conj z)^6
       + 9220848*(conj z)^5 - 32729060*(conj z)^4 + 68016480*(conj z)^3 - 92549256*(conj z)^2
       + 84505968*(conj z) - 47417063)*h

set_option maxHeartbeats 3000000 in
lemma pos16 (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : 0 < edge16 x := by
  by_cases hu0 : x ≤ 1
  · have hv : 0 ≤ (1-x) := by linarith
    have eq : edge16 x = (
            4690509824*x*(1-x)^9 + 44534071296*x^2*(1-x)^8 + 188504211456*x^3*(1-x)^7 + 467037519872*x^4*(1-x)^6
             + 746683564032*x^5*(1-x)^5 + 799121670144*x^6*(1-x)^4 + 572659204096*x^7*(1-x)^3
             + 266587668480*x^8*(1-x)^2 + 64224067584*x^9*(1-x) + 7877623808*x^10) / 1024 := by
      unfold edge16
      ring
    rw [eq]
    positivity
  have hu1 := hx2
  have hv : 0 ≤ (2-x) := by linarith
  have ht : 0 < (x-1) := by linarith
  have eq : edge16 x = (
            7877623808*(2-x)^10 + 93328408576*(x-1)*(2-x)^9 + 528526737408*(x-1)^2*(2-x)^8 + 2006996615168*(x-1)^3*(2-x)^7
             + 5949954260992*(x-1)^4*(2-x)^6 + 14220116951040*(x-1)^5*(2-x)^5 + 26104937119744*(x-1)^6*(2-x)^4
             + 34307582590976*(x-1)^7*(2-x)^3 + 29880764596224*(x-1)^8*(2-x)^2 + 15348902690816*(x-1)^9*(2-x)
             + 3513263915008*(x-1)^10) / 1024 := by
    unfold edge16
    ring
  rw [eq]
  positivity

theorem nearest_mult_16 {P : ℂ[X]} (h : Normal P 16) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : 5 ≤ rootMultiplicity z P.derivative) : Sharp P 16 := by
  apply repeated_test (n:=10) h (by decide) (by decide) hz hm hk
  intro w hw he
  have hd : Differentiable ℂ sec16 := by unfold sec16; fun_prop
  have hb (u : ℂ) (hu : ‖u‖ = 1) (hne : u ≠ 1) : 3003 < ‖sec16 u‖ := by
    have hpos := pos16 (1-u.re) (sub_pos.mpr (unit_re hu.le hne))
      (by linarith [(neg_le_abs u.re).trans (abs_re_le_norm u)])
    rw [← norm16 u hu] at hpos
    nlinarith [norm_nonneg (sec16 u)]
  have hone : ‖sec16 1‖ = 3003 := by norm_num [sec16]
  have he' := annular_test (by norm_num) hd free16 hb hone w hw he
  rw [← link16,norm_mul,Complex.norm_ofNat] at he'
  norm_num at he' ⊢
  linarith

#print axioms link16
#print axioms free16
#print axioms norm16
#print axioms pos16
#print axioms nearest_mult_16

end DualSmaleMeanValue
