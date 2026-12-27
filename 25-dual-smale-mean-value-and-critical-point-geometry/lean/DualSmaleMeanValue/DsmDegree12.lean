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

def sec12 (z : ℂ) : ℂ :=
  495 - 792*z + 924*z^2 - 792*z^3 + 495*z^4 - 220*z^5 + 66*z^6 - 12*z^7 + 1*z^8

set_option maxHeartbeats 4000000 in
lemma link12 (z : ℂ) :
    165 * ((12:ℂ) * block 3 8 z) = sec12 z := by
  change 165 * ((12:ℂ) * block 3 (0+1+1+1+1+1+1+1+1) z) = _
  simp only [block_next,block_zero,sec12]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
lemma free12 (z : ℂ) (hz : ‖z‖ ≤ 1) : sec12 z ≠ 0 := by
  let A0 : ℂ := 495 - 792*z + 924*z^2 - 792*z^3 + 495*z^4 - 220*z^5 + 66*z^6 - 12*z^7 + 1*z^8
  let B0 : ℂ := 1 - 12*z + 66*z^2 - 220*z^3 + 495*z^4 - 792*z^5 + 924*z^6 - 792*z^7 + 495*z^8
  let A1 : ℂ := 9424 - 15078*z + 17589*z^2 - 15070*z^3 + 9405*z^4 - 4158*z^5 + 1221*z^6 - 198*z^7
  let B1 : ℂ := -198 + 1221*z - 4158*z^2 + 9405*z^3 - 15070*z^4 + 17589*z^5 - 15078*z^6 + 9424*z^7
  let A2 : ℂ := 44386286 - 70926657*z + 82467726*z^2 - 70078745*z^3 + 42824430*z^4 - 17851185*z^5 + 4260630*z^6
  let B2 : ℂ := 4260630 - 17851185*z + 42824430*z^2 - 70078745*z^3 + 82467726*z^4 - 70926657*z^5 + 44386286*z^6
  let A3 : ℂ := 414259214108 - 651976567971*z + 738110573178*z^2 - 596764773935*z^3 + 328831267050*z^4
       - 104022826875*z^5
  let B3 : ℂ := -104022826875 + 328831267050*z - 596764773935*z^2 + 738110573178*z^3 - 651976567971*z^4
       + 414259214108*z^5
  let A4 : ℂ := 381317276247067 - 559398347074254*z + 577921385816247*z^2 - 404190652110190*z^3 + 162214486476075*z^4
  let B4 : ℂ := 162214486476075 - 404190652110190*z + 577921385816247*z^2 - 559398347074254*z^3 + 381317276247067*z^4
  let A5 : ℂ := 1365508061278765538 - 1694054548992372756*z + 1451904682007429133*z^2 - 726758062866186560*z^3
  let B5 : ℂ := -726758062866186560 + 1451904682007429133*z - 1694054548992372756*z^2 + 1365508061278765538*z^3
  let A6 : ℂ := 11098485114530942038918 - 10447630689235229760156*z + 6240199454954197750743*z^2
  let B6 : ℂ := 6240199454954197750743 - 10447630689235229760156*z + 11098485114530942038918*z^2
  let A7 : ℂ := 42655628078267 - 25702656230532*z
  let B7 : ℂ := -25702656230532 + 42655628078267*z
  have h8 : Good 1 1 := ⟨one_ne_zero, le_rfl⟩
  have h7 : Good A7 B7 := by
    apply descend hz h8 (a:=42655628078267) (b:=-25702656230532) (g:=1158876069446534640348720265)
    · norm_num
    · norm_num
    all_goals dsimp only [A7,B7]; push_cast; ring
  have h6 : Good A6 B6 := by
    apply descend hz h7 (a:=11098485114530942038918) (b:=6240199454954197750743) (g:=1974798787285294551499294006025)
    · norm_num
    · norm_num
    all_goals dsimp only [A6,B6,A7,B7]; push_cast; ring
  have h5 : Good A5 B5 := by
    apply descend hz h6 (a:=1365508061278765538) (b:=-726758062866186560) (g:=120415981972758)
    · norm_num
    · norm_num
    all_goals dsimp only [A5,B5,A6,B6]; push_cast; ring
  have h4 : Good A4 B4 := by
    apply descend hz h5 (a:=381317276247067) (b:=162214486476075) (g:=87212466128)
    · norm_num
    · norm_num
    all_goals dsimp only [A4,B4,A5,B5]; push_cast; ring
  have h3 : Good A3 B3 := by
    apply descend hz h4 (a:=414259214108) (b:=-104022826875) (g:=421669717)
    · norm_num
    · norm_num
    all_goals dsimp only [A3,B3,A4,B4]; push_cast; ring
  have h2 : Good A2 B2 := by
    apply descend hz h3 (a:=44386286) (b:=4260630) (g:=4712)
    · norm_num
    · norm_num
    all_goals dsimp only [A2,B2,A3,B3]; push_cast; ring
  have h1 : Good A1 B1 := by
    apply descend hz h2 (a:=9424) (b:=-198) (g:=2)
    · norm_num
    · norm_num
    all_goals dsimp only [A1,B1,A2,B2]; push_cast; ring
  have h0 : Good A0 B0 := by
    apply descend hz h1 (a:=495) (b:=1) (g:=26)
    · norm_num
    · norm_num
    all_goals dsimp only [A0,B0,A1,B1]; push_cast; ring
  exact h0.1

def edge12 (x : ℝ) : ℝ :=
  12960*x + 5544*x^2 + 1760*x^3 + 21120*x^6 - 152064*x^7 + 126720*x^8

set_option maxHeartbeats 4000000 in
lemma norm12 (z : ℂ) (hz : ‖z‖ = 1) :
    ‖sec12 z‖^2 - 165^2 = edge12 (1-z.re) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hz]; norm_num
  have t : (z.re : ℂ) = (z+conj z)/2 := by rw [Complex.add_conj]; push_cast; ring
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← Complex.mul_conj, edge12]
  push_cast
  rw [t]
  simp only [sec12,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
  linear_combination (1*z^7*(conj z)^7 - 12*z^7*(conj z)^6 + 66*z^7*(conj z)^5 - 220*z^7*(conj z)^4 + 495*z^7*(conj z)^3
       - 792*z^7*(conj z)^2 + 924*z^7*(conj z) - 792*z^7 - 12*z^6*(conj z)^7 + 145*z^6*(conj z)^6
       - 804*z^6*(conj z)^5 + 2706*z^6*(conj z)^4 - 6160*z^6*(conj z)^3 + 9999*z^6*(conj z)^2
       - 11880*z^6*(conj z) + 6468*z^6 + 66*z^5*(conj z)^7 - 804*z^5*(conj z)^6 + 4501*z^5*(conj z)^5
       - 15324*z^5*(conj z)^4 + 35376*z^5*(conj z)^3 - 58432*z^5*(conj z)^2 + 57123*z^5*(conj z)
       - 17028*z^5 - 220*z^4*(conj z)^7 + 2706*z^4*(conj z)^6 - 15324*z^4*(conj z)^5
       + 52901*z^4*(conj z)^4 - 124224*z^4*(conj z)^3 + 181896*z^4*(conj z)^2 - 120340*z^4*(conj z)
       - 3465*z^4 + 495*z^3*(conj z)^7 - 6160*z^3*(conj z)^6 + 35376*z^3*(conj z)^5 - 124224*z^3*(conj z)^4
       + 263276*z^3*(conj z)^3 - 280644*z^3*(conj z)^2 + 52206*z^3*(conj z) + 117260*z^3
       - 792*z^2*(conj z)^7 + 9999*z^2*(conj z)^6 - 58432*z^2*(conj z)^5 + 181896*z^2*(conj z)^4
       - 280644*z^2*(conj z)^3 + 107780*z^2*(conj z)^2 + 246828*z^2*(conj z) - 286770*z^2
       + 924*z*(conj z)^7 - 11880*z*(conj z)^6 + 57123*z*(conj z)^5 - 120340*z*(conj z)^4
       + 52206*z*(conj z)^3 + 246828*z*(conj z)^2 - 487804*z*(conj z) + 339360*z - 792*(conj z)^7
       + 6468*(conj z)^6 - 17028*(conj z)^5 - 3465*(conj z)^4 + 117260*(conj z)^3 - 286770*(conj z)^2
       + 339360*(conj z) - 201760)*h

set_option maxHeartbeats 3000000 in
lemma pos12 (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : 0 < edge12 x := by
  by_cases hu0 : x ≤ 1
  · have hv : 0 ≤ (1-x) := by linarith
    have eq : edge12 x = (
            3317760*x*(1-x)^7 + 24643584*x^2*(1-x)^6 + 78639104*x^3*(1-x)^5 + 139663360*x^4*(1-x)^4
             + 149012480*x^5*(1-x)^3 + 100874240*x^6*(1-x)^2 + 5877760*x^7*(1-x) + 4106240*x^8) / 256 := by
      unfold edge12
      ring
    rw [eq]
    positivity
  have hu1 := hx2
  have hv : 0 ≤ (2-x) := by linarith
  have ht : 0 < (x-1) := by linarith
  have eq : edge12 x = (
            4106240*(2-x)^8 + 59822080*(x-1)*(2-x)^7 + 478484480*(x-1)^2*(2-x)^6 + 2407342080*(x-1)^3*(2-x)^5
             + 7655208960*(x-1)^4*(2-x)^4 + 15284883456*(x-1)^5*(2-x)^3 + 18602076160*(x-1)^6*(2-x)^2
             + 12639223808*(x-1)^7*(2-x) + 3683835904*(x-1)^8) / 256 := by
    unfold edge12
    ring
  rw [eq]
  positivity

theorem nearest_mult_12 {P : ℂ[X]} (h : Normal P 12) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : 3 ≤ rootMultiplicity z P.derivative) : Sharp P 12 := by
  apply repeated_test (n:=8) h (by decide) (by decide) hz hm hk
  intro w hw he
  have hd : Differentiable ℂ sec12 := by unfold sec12; fun_prop
  have hb (u : ℂ) (hu : ‖u‖ = 1) (hne : u ≠ 1) : 165 < ‖sec12 u‖ := by
    have hpos := pos12 (1-u.re) (sub_pos.mpr (unit_re hu.le hne))
      (by linarith [(neg_le_abs u.re).trans (abs_re_le_norm u)])
    rw [← norm12 u hu] at hpos
    nlinarith [norm_nonneg (sec12 u)]
  have hone : ‖sec12 1‖ = 165 := by norm_num [sec12]
  have he' := annular_test (by norm_num) hd free12 hb hone w hw he
  rw [← link12,norm_mul,Complex.norm_ofNat] at he'
  norm_num at he' ⊢
  linarith

#print axioms link12
#print axioms free12
#print axioms norm12
#print axioms pos12
#print axioms nearest_mult_12

end DualSmaleMeanValue
