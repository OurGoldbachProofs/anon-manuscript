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

def sec11 (z : ℂ) : ℂ :=
  330 - 462*z + 462*z^2 - 330*z^3 + 165*z^4 - 55*z^5 + 11*z^6 - 1*z^7

set_option maxHeartbeats 4000000 in
lemma link11 (z : ℂ) :
    120 * ((11:ℂ) * block 3 7 z) = sec11 z := by
  change 120 * ((11:ℂ) * block 3 (0+1+1+1+1+1+1+1) z) = _
  simp only [block_next,block_zero,sec11]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
lemma free11 (z : ℂ) (hz : ‖z‖ ≤ 1) : sec11 z ≠ 0 := by
  let A0 : ℂ := 330 - 462*z + 462*z^2 - 330*z^3 + 165*z^4 - 55*z^5 + 11*z^6 - 1*z^7
  let B0 : ℂ := -1 + 11*z - 55*z^2 + 165*z^3 - 330*z^4 + 462*z^5 - 462*z^6 + 330*z^7
  let A1 : ℂ := 108899 - 152449*z + 152405*z^2 - 108735*z^3 + 54120*z^4 - 17688*z^5 + 3168*z^6
  let B1 : ℂ := 3168 - 17688*z + 54120*z^2 - 108735*z^3 + 152405*z^4 - 152449*z^5 + 108899*z^6
  let A2 : ℂ := 11848955977 - 16545508067*z + 16425299935*z^2 - 11496660285*z^3 + 5410794840*z^4 - 1443247080*z^5
  let B2 : ℂ := -1443247080 + 5410794840*z - 11496660285*z^2 + 16425299935*z^3 - 16545508067*z^4 + 11848955977*z^5
  let A3 : ℂ := 1270119979163771 - 1728554742005641*z + 1634818817920805*z^2 - 1033229464275855*z^3 + 369452553787680*z^4
  let B3 : ℂ := 369452553787680 - 1033229464275855*z + 1634818817920805*z^2 - 1728554742005641*z^3 + 1270119979163771*z^4
  let A4 : ℂ := 124627821627253860433 - 153071937493472484443*z + 124266480401416376815*z^2 - 56857871963520319725*z^3
  let B4 : ℂ := -56857871963520319725 + 124266480401416376815*z - 153071937493472484443*z^2 + 124627821627253860433*z^3
  let A5 : ℂ := 1210444340013473012084773 - 1182122032475408295618083*z + 667625523748632047149540*z^2
  let B5 : ℂ := 667625523748632047149540 - 1182122032475408295618083*z + 1210444340013473012084773*z^2
  let A6 : ℂ := 233681878007681 - 147087444356171*z
  let B6 : ℂ := -147087444356171 + 233681878007681*z
  have h7 : Good 1 1 := ⟨one_ne_zero, le_rfl⟩
  have h6 : Good A6 B6 := by
    apply descend hz h7 (a:=233681878007681) (b:=-147087444356171) (g:=32972503821967004849189216520)
    · norm_num
    · norm_num
    all_goals dsimp only [A6,B6]; push_cast; ring
  have h5 : Good A5 B5 := by
    apply descend hz h6 (a:=1210444340013473012084773) (b:=667625523748632047149540) (g:=4362561911097394427892170765956809)
    · norm_num
    · norm_num
    all_goals dsimp only [A5,B5,A6,B6]; push_cast; ring
  have h4 : Good A4 B4 := by
    apply descend hz h5 (a:=124627821627253860433) (b:=-56857871963520319725) (g:=10160959833310168)
    · norm_num
    · norm_num
    all_goals dsimp only [A4,B4,A5,B5]; push_cast; ring
  have h3 : Good A3 B3 := by
    apply descend hz h4 (a:=1270119979163771) (b:=369452553787680) (g:=11848955977)
    · norm_num
    · norm_num
    all_goals dsimp only [A3,B3,A4,B4]; push_cast; ring
  have h2 : Good A2 B2 := by
    apply descend hz h3 (a:=11848955977) (b:=-1443247080) (g:=108899)
    · norm_num
    · norm_num
    all_goals dsimp only [A2,B2,A3,B3]; push_cast; ring
  have h1 : Good A1 B1 := by
    apply descend hz h2 (a:=108899) (b:=3168) (g:=1)
    · norm_num
    · norm_num
    all_goals dsimp only [A1,B1,A2,B2]; push_cast; ring
  have h0 : Good A0 B0 := by
    apply descend hz h1 (a:=330) (b:=-1) (g:=1)
    · norm_num
    · norm_num
    all_goals dsimp only [A0,B0,A1,B1]; push_cast; ring
  exact h0.1

def edge11 (x : ℝ) : ℝ :=
  7392*x + 3520*x^2 + 1320*x^3 - 33792*x^6 + 42240*x^7

set_option maxHeartbeats 4000000 in
lemma norm11 (z : ℂ) (hz : ‖z‖ = 1) :
    ‖sec11 z‖^2 - 120^2 = edge11 (1-z.re) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj,normSq_eq_norm_sq,hz]; norm_num
  have t : (z.re : ℂ) = (z+conj z)/2 := by rw [Complex.add_conj]; push_cast; ring
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← Complex.mul_conj, edge11]
  push_cast
  rw [t]
  simp only [sec11,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
  linear_combination (1*z^6*(conj z)^6 - 11*z^6*(conj z)^5 + 55*z^6*(conj z)^4 - 165*z^6*(conj z)^3 + 330*z^6*(conj z)^2
       - 462*z^6*(conj z) + 462*z^6 - 11*z^5*(conj z)^6 + 122*z^5*(conj z)^5 - 616*z^5*(conj z)^4
       + 1870*z^5*(conj z)^3 - 3795*z^5*(conj z)^2 + 5412*z^5*(conj z) - 3234*z^5 + 55*z^4*(conj z)^6
       - 616*z^4*(conj z)^5 + 3147*z^4*(conj z)^4 - 9691*z^4*(conj z)^3 + 20020*z^4*(conj z)^2
       - 22275*z^4*(conj z) + 6270*z^4 - 165*z^3*(conj z)^6 + 1870*z^3*(conj z)^5 - 9691*z^3*(conj z)^4
       + 30372*z^3*(conj z)^3 - 52591*z^3*(conj z)^2 + 34870*z^3*(conj z) + 8415*z^3
       + 330*z^2*(conj z)^6 - 3795*z^2*(conj z)^5 + 20020*z^2*(conj z)^4 - 52591*z^2*(conj z)^3
       + 57432*z^2*(conj z)^2 + 8789*z^2*(conj z) - 55550*z^2 - 462*z*(conj z)^6 + 5412*z*(conj z)^5
       - 22275*z*(conj z)^4 + 34870*z*(conj z)^3 + 8789*z*(conj z)^2 - 93444*z*(conj z)
       + 96800*z + 462*(conj z)^6 - 3234*(conj z)^5 + 6270*(conj z)^4 + 8415*(conj z)^3
       - 55550*(conj z)^2 + 96800*(conj z) - 73820)*h

set_option maxHeartbeats 3000000 in
lemma pos11 (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : 0 < edge11 x := by
  by_cases hu0 : x ≤ 1
  · have hv : 0 ≤ (1-x) := by linarith
    have eq : edge11 x = (
            946176*x*(1-x)^6 + 6127616*x^2*(1-x)^5 + 16614400*x^3*(1-x)^4 + 24104960*x^4*(1-x)^3
             + 19712000*x^5*(1-x)^2 + 4280320*x^6*(1-x) + 2647040*x^7) / 128 := by
      unfold edge11
      ring
    rw [eq]
    positivity
  have hu1 := hx2
  have hv : 0 ≤ (2-x) := by linarith
  have ht : 0 < (x-1) := by linarith
  have eq : edge11 x = (
            2647040*(2-x)^7 + 32778240*(x-1)*(2-x)^6 + 190699520*(x-1)^2*(2-x)^5 + 657367040*(x-1)^3*(2-x)^4
             + 1409745920*(x-1)^4*(2-x)^3 + 1843533824*(x-1)^5*(2-x)^2 + 1345462272*(x-1)^6*(2-x)
             + 420282368*(x-1)^7) / 128 := by
    unfold edge11
    ring
  rw [eq]
  positivity

theorem nearest_mult_11 {P : ℂ[X]} (h : Normal P 11) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : 3 ≤ rootMultiplicity z P.derivative) : Sharp P 11 := by
  apply repeated_test (n:=7) h (by decide) (by decide) hz hm hk
  intro w hw he
  have hd : Differentiable ℂ sec11 := by unfold sec11; fun_prop
  have hb (u : ℂ) (hu : ‖u‖ = 1) (hne : u ≠ 1) : 120 < ‖sec11 u‖ := by
    have hpos := pos11 (1-u.re) (sub_pos.mpr (unit_re hu.le hne))
      (by linarith [(neg_le_abs u.re).trans (abs_re_le_norm u)])
    rw [← norm11 u hu] at hpos
    nlinarith [norm_nonneg (sec11 u)]
  have hone : ‖sec11 1‖ = 120 := by norm_num [sec11]
  have he' := annular_test (by norm_num) hd free11 hb hone w hw he
  rw [← link11,norm_mul,Complex.norm_ofNat] at he'
  norm_num at he' ⊢
  linarith

#print axioms link11
#print axioms free11
#print axioms norm11
#print axioms pos11
#print axioms nearest_mult_11

end DualSmaleMeanValue
