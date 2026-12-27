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

def sec13 (z : ℂ) : ℂ :=
  1287 - 1716*z + 1716*z^2 - 1287*z^3 + 715*z^4 - 286*z^5 + 78*z^6 - 13*z^7 + 1*z^8

set_option maxHeartbeats 4000000 in
lemma link13 (z : ℂ) :
    495 * ((13:ℂ) * block 4 8 z) = sec13 z := by
  change 495 * ((13:ℂ) * block 4 (0+1+1+1+1+1+1+1+1) z) = _
  simp only [block_next,block_zero,sec13]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
lemma free13 (z : ℂ) (hz : ‖z‖ ≤ 1) : sec13 z ≠ 0 := by
  let A0 : ℂ := 1287 - 1716*z + 1716*z^2 - 1287*z^3 + 715*z^4 - 286*z^5 + 78*z^6 - 13*z^7 + 1*z^8
  let B0 : ℂ := 1 - 13*z + 78*z^2 - 286*z^3 + 715*z^4 - 1287*z^5 + 1716*z^6 - 1716*z^7 + 1287*z^8
  let A1 : ℂ := 1656368 - 2208479*z + 2208414*z^2 - 1656083*z^3 + 919490*z^4 - 366795*z^5 + 98670*z^6
       - 15015*z^7
  let B1 : ℂ := -15015 + 98670*z - 366795*z^2 + 919490*z^3 - 1656083*z^4 + 2208414*z^5 - 2208479*z^6
       + 1656368*z^7
  let A2 : ℂ := 391904214457 - 522367487746*z + 521776979061*z^2 - 389896677742*z^3 + 214021103725*z^4
       - 82055452050*z^5 + 18610502625*z^6
  let B2 : ℂ := 18610502625 - 82055452050*z + 214021103725*z^2 - 389896677742*z^3 + 521776979061*z^4
       - 522367487746*z^5 + 391904214457*z^6
  let A3 : ℂ := 647620539341753651 - 858708020898981578*z + 847350889123538748*z^2 - 615093896076798281*z^3
       + 313430762281454675*z^4 - 94818598179633900*z^5
  let B3 : ℂ := -94818598179633900 + 313430762281454675*z - 615093896076798281*z^2 + 847350889123538748*z^3
       - 858708020898981578*z^4 + 647620539341753651*z^5
  let A4 : ℂ := 7330751925943101691270951 - 9402259702631506524993478*z + 8759988704673713439388248*z^2
       - 5680009651937679686437381*z^3 + 2171293209677156351332975*z^4
  let B4 : ℂ := 2171293209677156351332975 - 5680009651937679686437381*z + 8759988704673713439388248*z^2
       - 9402259702631506524993478*z^3 + 7330751925943101691270951*z^4
  let A5 : ℂ := 3604801225932921946519787646256 - 4161215932363531445928490239793*z + 3323286468445622257668962129088*z^2
       - 1560561041247167331345998935911*z^3
  let B5 : ℂ := -1560561041247167331345998935911 + 3323286468445622257668962129088*z - 4161215932363531445928490239793*z^2
       + 3604801225932921946519787646256*z^3
  let A6 : ℂ := 288080710456468129741381541490159173 - 267753294667189280828765312307007568*z + 149669657976040880489094155223015171*z^2
  let B6 : ℂ := 149669657976040880489094155223015171 - 267753294667189280828765312307007568*z + 288080710456468129741381541490159173*z^2
  let A7 : ℂ := 568760511327691224613 - 347886630752347997986*z
  let B7 : ℂ := -347886630752347997986 + 568760511327691224613*z
  have h8 : Good 1 1 := ⟨one_ne_zero, le_rfl⟩
  have h7 : Good A7 B7 := by
    apply descend hz h8 (a:=568760511327691224613) (b:=-347886630752347997986) (g:=202463411389516258050372688740825356943573)
    · norm_num
    · norm_num
    all_goals dsimp only [A7,B7]; push_cast; ring
  have h6 : Good A6 B6 := by
    apply descend hz h7 (a:=288080710456468129741381541490159173) (b:=149669657976040880489094155223015171) (g:=106529001243424492240156550370259589580725114045776)
    · norm_num
    · norm_num
    all_goals dsimp only [A6,B6,A7,B7]; push_cast; ring
  have h5 : Good A5 B5 := by
    apply descend hz h6 (a:=3604801225932921946519787646256) (b:=-1560561041247167331345998935911) (g:=36653759629715508456354755)
    · norm_num
    · norm_num
    all_goals dsimp only [A5,B5,A6,B6]; push_cast; ring
  have h4 : Good A4 B4 := by
    apply descend hz h5 (a:=7330751925943101691270951) (b:=2171293209677156351332975) (g:=13600031326176826671)
    · norm_num
    · norm_num
    all_goals dsimp only [A4,B4,A5,B5]; push_cast; ring
  have h3 : Good A3 B3 := by
    apply descend hz h4 (a:=647620539341753651) (b:=-94818598179633900) (g:=55986316351)
    · norm_num
    · norm_num
    all_goals dsimp only [A3,B3,A4,B4]; push_cast; ring
  have h2 : Good A2 B2 := by
    apply descend hz h3 (a:=391904214457) (b:=18610502625) (g:=236624)
    · norm_num
    · norm_num
    all_goals dsimp only [A2,B2,A3,B3]; push_cast; ring
  have h1 : Good A1 B1 := by
    apply descend hz h2 (a:=1656368) (b:=-15015) (g:=7)
    · norm_num
    · norm_num
    all_goals dsimp only [A1,B1,A2,B2]; push_cast; ring
  have h0 : Good A0 B0 := by
    apply descend hz h1 (a:=1287) (b:=1) (g:=1)
    · norm_num
    · norm_num
    all_goals dsimp only [A0,B0,A1,B1]; push_cast; ring
  exact h0.1

def edge13 (x : ℝ) : ℝ :=
  128700*x + 65520*x^2 + 30888*x^3 + 11440*x^4 - 274560*x^7 + 329472*x^8

set_option maxHeartbeats 4000000 in
lemma norm13 (z : ℂ) (hz : ‖z‖ = 1) :
    ‖sec13 z‖^2 - 495^2 = edge13 (1-z.re) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hz]; norm_num
  have t : (z.re : ℂ) = (z+conj z)/2 := by rw [Complex.add_conj]; push_cast; ring
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← Complex.mul_conj, edge13]
  push_cast
  rw [t]
  simp only [sec13,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
  linear_combination (1*z^7*(conj z)^7 - 13*z^7*(conj z)^6 + 78*z^7*(conj z)^5 - 286*z^7*(conj z)^4 + 715*z^7*(conj z)^3
       - 1287*z^7*(conj z)^2 + 1716*z^7*(conj z) - 1716*z^7 - 13*z^6*(conj z)^7 + 170*z^6*(conj z)^6
       - 1027*z^6*(conj z)^5 + 3796*z^6*(conj z)^4 - 9581*z^6*(conj z)^3 + 17446*z^6*(conj z)^2
       - 23595*z^6*(conj z) + 13728*z^6 + 78*z^5*(conj z)^7 - 1027*z^5*(conj z)^6 + 6254*z^5*(conj z)^5
       - 23335*z^5*(conj z)^4 + 59566*z^5*(conj z)^3 - 109967*z^5*(conj z)^2 + 115258*z^5*(conj z)
       - 28314*z^5 - 286*z^4*(conj z)^7 + 3796*z^4*(conj z)^6 - 23335*z^4*(conj z)^5
       + 88050*z^4*(conj z)^4 - 227825*z^4*(conj z)^3 + 355576*z^4*(conj z)^2 - 213356*z^4*(conj z)
       - 78650*z^4 + 715*z^3*(conj z)^7 - 9581*z^3*(conj z)^6 + 59566*z^3*(conj z)^5
       - 227825*z^3*(conj z)^4 + 509185*z^3*(conj z)^3 - 502385*z^3*(conj z)^2 - 129194*z^3*(conj z)
       + 541684*z^3 - 1287*z^2*(conj z)^7 + 17446*z^2*(conj z)^6 - 109967*z^2*(conj z)^5
       + 355576*z^2*(conj z)^4 - 502385*z^2*(conj z)^3 - 116726*z^2*(conj z)^2 + 1253083*z^2*(conj z)
       - 1286922*z^2 + 1716*z*(conj z)^7 - 23595*z*(conj z)^6 + 115258*z*(conj z)^5 - 213356*z*(conj z)^4
       - 129194*z*(conj z)^3 + 1253083*z*(conj z)^2 - 2221400*z*(conj z) + 1652482*z
       - 1716*(conj z)^7 + 13728*(conj z)^6 - 28314*(conj z)^5 - 78650*(conj z)^4 + 541684*(conj z)^3
       - 1286922*(conj z)^2 + 1652482*(conj z) - 1119884)*h

set_option maxHeartbeats 3000000 in
lemma pos13 (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : 0 < edge13 x := by
  by_cases hu0 : x ≤ 1
  · have hv : 0 ≤ (1-x) := by linarith
    have eq : edge13 x = (
            32947200*x*(1-x)^7 + 247403520*x^2*(1-x)^6 + 800437248*x^3*(1-x)^5 + 1447214080*x^4*(1-x)^4
             + 1579402240*x^5*(1-x)^3 + 1040133120*x^6*(1-x)^2 + 312232960*x^7*(1-x) + 74613760*x^8) / 256 := by
      unfold edge13
      ring
    rw [eq]
    positivity
  have hu1 := hx2
  have hv : 0 ≤ (2-x) := by linarith
  have ht : 0 < (x-1) := by linarith
  have eq : edge13 x = (
            74613760*(2-x)^8 + 881587200*(x-1)*(2-x)^7 + 5025612800*(x-1)^2*(2-x)^6 + 18101591040*(x-1)^3*(2-x)^5
             + 44203361280*(x-1)^4*(2-x)^4 + 72879885312*(x-1)^5*(2-x)^3 + 77344996352*(x-1)^6*(2-x)^2
             + 47539774464*(x-1)^7*(2-x) + 12838598656*(x-1)^8) / 256 := by
    unfold edge13
    ring
  rw [eq]
  positivity

theorem nearest_mult_13 {P : ℂ[X]} (h : Normal P 13) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : 4 ≤ rootMultiplicity z P.derivative) : Sharp P 13 := by
  apply repeated_test (n:=8) h (by decide) (by decide) hz hm hk
  intro w hw he
  have hd : Differentiable ℂ sec13 := by unfold sec13; fun_prop
  have hb (u : ℂ) (hu : ‖u‖ = 1) (hne : u ≠ 1) : 495 < ‖sec13 u‖ := by
    have hpos := pos13 (1-u.re) (sub_pos.mpr (unit_re hu.le hne))
      (by linarith [(neg_le_abs u.re).trans (abs_re_le_norm u)])
    rw [← norm13 u hu] at hpos
    nlinarith [norm_nonneg (sec13 u)]
  have hone : ‖sec13 1‖ = 495 := by norm_num [sec13]
  have he' := annular_test (by norm_num) hd free13 hb hone w hw he
  rw [← link13,norm_mul,Complex.norm_ofNat] at he'
  norm_num at he' ⊢
  linarith

#print axioms link13
#print axioms free13
#print axioms norm13
#print axioms pos13
#print axioms nearest_mult_13

end DualSmaleMeanValue
