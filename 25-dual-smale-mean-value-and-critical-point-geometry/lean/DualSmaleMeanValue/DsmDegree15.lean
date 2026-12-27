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

def sec15 (z : ℂ) : ℂ :=
  3003 - 5005*z + 6435*z^2 - 6435*z^3 + 5005*z^4 - 3003*z^5 + 1365*z^6 - 455*z^7 + 105*z^8
       - 15*z^9 + 1*z^10

set_option maxHeartbeats 4000000 in
lemma link15 (z : ℂ) :
    1001 * ((15:ℂ) * block 4 10 z) = sec15 z := by
  change 1001 * ((15:ℂ) * block 4 (0+1+1+1+1+1+1+1+1+1+1) z) = _
  simp only [block_next,block_zero,sec15]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
lemma free15 (z : ℂ) (hz : ‖z‖ ≤ 1) : sec15 z ≠ 0 := by
  let A0 : ℂ := 3003 - 5005*z + 6435*z^2 - 6435*z^3 + 5005*z^4 - 3003*z^5 + 1365*z^6 - 455*z^7 + 105*z^8
       - 15*z^9 + 1*z^10
  let B0 : ℂ := 1 - 15*z + 105*z^2 - 455*z^3 + 1365*z^4 - 3003*z^5 + 5005*z^6 - 6435*z^7 + 6435*z^8 - 5005*z^9
       + 3003*z^10
  let A1 : ℂ := 4509004 - 7515000*z + 9662100*z^2 - 9661925*z^3 + 7514325*z^4 - 4507503*z^5 + 2047045*z^6
       - 679965*z^7 + 154440*z^8 - 20020*z^9
  let B1 : ℂ := -20020 + 154440*z - 679965*z^2 + 2047045*z^3 - 4507503*z^4 + 7514325*z^5 - 9661925*z^6
       + 9662100*z^7 - 7515000*z^8 + 4509004*z^9
  let A2 : ℂ := 5082679067904 - 8470518292800*z + 10888208662275*z^2 - 10881169157950*z^3 + 8447970318060*z^4
       - 5043478067628*z^5 + 2259175588670*z^6 - 718132415715*z^7 + 136480069440*z^8
  let B2 : ℂ := 136480069440 - 718132415715*z + 2259175588670*z^2 - 5043478067628*z^3 + 8447970318060*z^4
       - 10881169157950*z^5 + 10888208662275*z^6 - 8470518292800*z^7 + 5082679067904*z^8
  let A3 : ℂ := 39758410335364416 - 66156078511568475*z + 84757782264198050*z^2 - 84117425680904980*z^3
       + 64354786195949340*z^4 - 37193046404576062*z^5 + 15396109221047555*z^6 - 3841048551199860*z^7
  let B3 : ℂ := -3841048551199860 + 15396109221047555*z - 37193046404576062*z^2 + 64354786195949340*z^3
       - 84117425680904980*z^4 + 84757782264198050*z^5 - 66156078511568475*z^6 + 39758410335364416*z^7
  let A4 : ℂ := 19718451847948816721196 - 32375030925528795865925*z + 40633366411770809662930*z^2 - 38999089756150137502980*z^3
       + 28149499593760263185740*z^4 - 14520564493176990470222*z^5 + 4508061845973981500205*z^6
  let B4 : ℂ := 4508061845973981500205 - 14520564493176990470222*z + 28149499593760263185740*z^2 - 38999089756150137502980*z^3
       + 40633366411770809662930*z^4 - 32375030925528795865925*z^5 + 19718451847948816721196*z^6
  let A5 : ℂ := 5338567560753517844618724198051 - 8300264203878691197928445176190*z + 9769318632589021444998067598380*z^2
       - 8593860350749706427082919119980*z^3 + 5387710638399168996329001105790*z^4 - 2033674372984121134813596557507*z^5
  let B5 : ℂ := -2033674372984121134813596557507 + 5387710638399168996329001105790*z - 8593860350749706427082919119980*z^2
       + 9769318632589021444998067598380*z^3 - 8300264203878691197928445176190*z^4 + 5338567560753517844618724198051*z^5
  let A6 : ℂ := 695035071083011309729403682708290652463 - 951494733987330939261077320382831207915*z + 989217764936344938142943219836048867005*z^2
       - 742013185527617358733296733013599491455*z^3 + 338970588908247121154552894201373867115*z^4
  let B6 : ℂ := 338970588908247121154552894201373867115 - 742013185527617358733296733013599491455*z + 989217764936344938142943219836048867005*z^2
       - 951494733987330939261077320382831207915*z^3 + 695035071083011309729403682708290652463*z^4
  let A7 : ℂ := 1567379458750424995034042829144174480236271226 - 1744601298741423955630912648129758619518003780*z
       + 1499488508607720147706136082795745959497303085*z^2 - 822473166113379853819337577076083862234421510*z^3
  let B7 : ℂ := -822473166113379853819337577076083862234421510 + 1499488508607720147706136082795745959497303085*z
       - 1744601298741423955630912648129758619518003780*z^2 + 1567379458750424995034042829144174480236271226*z^3
  let A8 : ℂ := 142296277379232363263328356435063219813454806238464 - 119991001620510629617896718967676456282758297296395*z
       + 73168148976067110832400040921635705910621820439115*z^2
  let B8 : ℂ := 73168148976067110832400040921635705910621820439115 - 119991001620510629617896718967676456282758297296395*z
       + 142296277379232363263328356435063219813454806238464*z^2
  let A9 : ℂ := 56413280653098575988347090033 - 31416258195225657188358079665*z
  let B9 : ℂ := -31416258195225657188358079665 + 56413280653098575988347090033*z
  have h10 : Good 1 1 := ⟨one_ne_zero, le_rfl⟩
  have h9 : Good A9 B9 := by
    apply descend hz h10 (a:=56413280653098575988347090033) (b:=-31416258195225657188358079665) (g:=2195476955056182829190470933533758785533280341612521428864)
    · norm_num
    · norm_num
    all_goals dsimp only [A9,B9]; push_cast; ring
  have h8 : Good A8 B8 := by
    apply descend hz h9 (a:=142296277379232363263328356435063219813454806238464) (b:=73168148976067110832400040921635705910621820439115) (g:=264027412676014550553502802253256237249751441049174133791691527390250487)
    · norm_num
    · norm_num
    all_goals dsimp only [A8,B8,A9,B9]; push_cast; ring
  have h7 : Good A7 B7 := by
    apply descend hz h8 (a:=1567379458750424995034042829144174480236271226) (b:=-822473166113379853819337577076083862234421510) (g:=12510631279494203575129266288749231744334)
    · norm_num
    · norm_num
    all_goals dsimp only [A7,B7,A8,B8]; push_cast; ring
  have h6 : Good A6 B6 := by
    apply descend hz h7 (a:=695035071083011309729403682708290652463) (b:=338970588908247121154552894201373867115) (g:=234896972673154785163223864714244)
    · norm_num
    · norm_num
    all_goals dsimp only [A6,B6,A7,B7]; push_cast; ring
  have h5 : Good A5 B5 := by
    apply descend hz h6 (a:=5338567560753517844618724198051) (b:=-2033674372984121134813596557507) (g:=35055025507464563059904)
    · norm_num
    · norm_num
    all_goals dsimp only [A5,B5,A6,B6]; push_cast; ring
  have h4 : Good A4 B4 := by
    apply descend hz h5 (a:=19718451847948816721196) (b:=4508061845973981500205) (g:=69025017943341)
    · norm_num
    · norm_num
    all_goals dsimp only [A4,B4,A5,B5]; push_cast; ring
  have h3 : Good A3 B3 := by
    apply descend hz h4 (a:=39758410335364416) (b:=-3841048551199860) (g:=79416860436)
    · norm_num
    · norm_num
    all_goals dsimp only [A3,B3,A4,B4]; push_cast; ring
  have h2 : Good A2 B2 := by
    apply descend hz h3 (a:=5082679067904) (b:=136480069440) (g:=649296576)
    · norm_num
    · norm_num
    all_goals dsimp only [A2,B2,A3,B3]; push_cast; ring
  have h1 : Good A1 B1 := by
    apply descend hz h2 (a:=4509004) (b:=-20020) (g:=4)
    · norm_num
    · norm_num
    all_goals dsimp only [A1,B1,A2,B2]; push_cast; ring
  have h0 : Good A0 B0 := by
    apply descend hz h1 (a:=3003) (b:=1) (g:=2)
    · norm_num
    · norm_num
    all_goals dsimp only [A0,B0,A1,B1]; push_cast; ring
  exact h0.1

def edge15 (x : ℝ) : ℝ :=
  471900*x + 207900*x^2 + 80080*x^3 + 21840*x^4 + 1647360*x^8 - 5125120*x^9 + 3075072*x^10

set_option maxHeartbeats 4000000 in
lemma norm15 (z : ℂ) (hz : ‖z‖ = 1) :
    ‖sec15 z‖^2 - 1001^2 = edge15 (1-z.re) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hz]; norm_num
  have t : (z.re : ℂ) = (z+conj z)/2 := by rw [Complex.add_conj]; push_cast; ring
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← Complex.mul_conj, edge15]
  push_cast
  rw [t]
  simp only [sec15,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
  linear_combination (1*z^9*(conj z)^9 - 15*z^9*(conj z)^8 + 105*z^9*(conj z)^7 - 455*z^9*(conj z)^6 + 1365*z^9*(conj z)^5
       - 3003*z^9*(conj z)^4 + 5005*z^9*(conj z)^3 - 6435*z^9*(conj z)^2 + 6435*z^9*(conj z)
       - 5005*z^9 - 15*z^8*(conj z)^9 + 226*z^8*(conj z)^8 - 1590*z^8*(conj z)^7 + 6930*z^8*(conj z)^6
       - 20930*z^8*(conj z)^5 + 46410*z^8*(conj z)^4 - 78078*z^8*(conj z)^3 + 101530*z^8*(conj z)^2
       - 102960*z^8*(conj z) + 51480*z^8 + 105*z^7*(conj z)^9 - 1590*z^7*(conj z)^8 + 11251*z^7*(conj z)^7
       - 49365*z^7*(conj z)^6 + 150255*z^7*(conj z)^5 - 336245*z^7*(conj z)^4 + 571935*z^7*(conj z)^3
       - 753753*z^7*(conj z)^2 + 642070*z^7*(conj z) - 178035*z^7 - 455*z^6*(conj z)^9
       + 6930*z^6*(conj z)^8 - 49365*z^6*(conj z)^7 + 218276*z^6*(conj z)^6 - 670440*z^6*(conj z)^5
       + 1516620*z^6*(conj z)^4 - 2613520*z^6*(conj z)^3 + 3139500*z^6*(conj z)^2 - 1879878*z^6*(conj z)
       - 15015*z^6 + 1365*z^5*(conj z)^9 - 20930*z^5*(conj z)^8 + 150255*z^5*(conj z)^7
       - 670440*z^5*(conj z)^6 + 2081501*z^5*(conj z)^5 - 4769535*z^5*(conj z)^4 + 7717815*z^5*(conj z)^3
       - 7193095*z^5*(conj z)^2 + 1653015*z^5*(conj z) + 2099097*z^5 - 3003*z^4*(conj z)^9
       + 46410*z^4*(conj z)^8 - 336245*z^4*(conj z)^7 + 1516620*z^4*(conj z)^6 - 4769535*z^4*(conj z)^5
       + 10342754*z^4*(conj z)^4 - 13493250*z^4*(conj z)^3 + 6501600*z^4*(conj z)^2 + 5915000*z^4*(conj z)
       - 7821450*z^4 + 5005*z^3*(conj z)^9 - 78078*z^3*(conj z)^8 + 571935*z^3*(conj z)^7
       - 2613520*z^3*(conj z)^6 + 7717815*z^3*(conj z)^5 - 13493250*z^3*(conj z)^4 + 9717129*z^3*(conj z)^3
       + 8353575*z^3*(conj z)^2 - 22552425*z^3*(conj z) + 15459535*z^3 - 6435*z^2*(conj z)^9
       + 101530*z^2*(conj z)^8 - 753753*z^2*(conj z)^7 + 3139500*z^2*(conj z)^6 - 7193095*z^2*(conj z)^5
       + 6501600*z^2*(conj z)^4 + 8353575*z^2*(conj z)^3 - 30555246*z^2*(conj z)^2 + 36133470*z^2*(conj z)
       - 19179510*z^2 + 6435*z*(conj z)^9 - 102960*z*(conj z)^8 + 642070*z*(conj z)^7
       - 1879878*z*(conj z)^6 + 1653015*z*(conj z)^5 + 5915000*z*(conj z)^4 - 22552425*z*(conj z)^3
       + 36133470*z*(conj z)^2 - 32397411*z*(conj z) + 15520605*z - 5005*(conj z)^9 + 51480*(conj z)^8
       - 178035*(conj z)^7 - 15015*(conj z)^6 + 2099097*(conj z)^5 - 7821450*(conj z)^4
       + 15459535*(conj z)^3 - 19179510*(conj z)^2 + 15520605*(conj z) - 7636976)*h

set_option maxHeartbeats 3000000 in
lemma pos15 (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : 0 < edge15 x := by
  by_cases hu0 : x ≤ 1
  · have hv : 0 ≤ (1-x) := by linarith
    have eq : edge15 x = (
            483225600*x*(1-x)^9 + 4561920000*x^2*(1-x)^8 + 19181240320*x^3*(1-x)^7 + 47148236800*x^4*(1-x)^6
             + 74664468480*x^5*(1-x)^5 + 78994227200*x^6*(1-x)^4 + 55830118400*x^7*(1-x)^3
             + 27101429760*x^8*(1-x)^2 + 4886016000*x^9*(1-x) + 388128768*x^10) / 1024 := by
      unfold edge15
      ring
    rw [eq]
    positivity
  have hu1 := hx2
  have hv : 0 ≤ (2-x) := by linarith
  have ht : 0 < (x-1) := by linarith
  have eq : edge15 x = (
            388128768*(2-x)^10 + 2876559360*(x-1)*(2-x)^9 + 9016320000*(x-1)^2*(2-x)^8 + 46810071040*(x-1)^3*(2-x)^7
             + 353442611200*(x-1)^4*(2-x)^6 + 1604638973952*(x-1)^5*(2-x)^5 + 4277359493120*(x-1)^6*(2-x)^4
             + 7005833953280*(x-1)^7*(2-x)^3 + 7010893455360*(x-1)^8*(2-x)^2 + 3959876751360*(x-1)^9*(2-x)
             + 972085174272*(x-1)^10) / 1024 := by
    unfold edge15
    ring
  rw [eq]
  positivity

theorem nearest_mult_15 {P : ℂ[X]} (h : Normal P 15) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : 4 ≤ rootMultiplicity z P.derivative) : Sharp P 15 := by
  apply repeated_test (n:=10) h (by decide) (by decide) hz hm hk
  intro w hw he
  have hd : Differentiable ℂ sec15 := by unfold sec15; fun_prop
  have hb (u : ℂ) (hu : ‖u‖ = 1) (hne : u ≠ 1) : 1001 < ‖sec15 u‖ := by
    have hpos := pos15 (1-u.re) (sub_pos.mpr (unit_re hu.le hne))
      (by linarith [(neg_le_abs u.re).trans (abs_re_le_norm u)])
    rw [← norm15 u hu] at hpos
    nlinarith [norm_nonneg (sec15 u)]
  have hone : ‖sec15 1‖ = 1001 := by norm_num [sec15]
  have he' := annular_test (by norm_num) hd free15 hb hone w hw he
  rw [← link15,norm_mul,Complex.norm_ofNat] at he'
  norm_num at he' ⊢
  linarith

#print axioms link15
#print axioms free15
#print axioms norm15
#print axioms pos15
#print axioms nearest_mult_15

end DualSmaleMeanValue
