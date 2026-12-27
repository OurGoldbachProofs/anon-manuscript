import UniformFaltingsCHMAndHigherRankChabauty.UfcModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc
open Polynomial
noncomputable section

def model642 : Six := ⟨82342800, -470135160, 52485681, 2396040466, 567207969, -985905640, 247747600⟩

def left642 : ℚ[X] :=
    (792690121839230281717363771885173008150544028282511376) * X ^ 0 +
    (1364549463966811919976431710729028773549582776027374286) * X ^ 1 +
    (-190496815543557858240919562483047751056760499363860172) * X ^ 2 +
    (-380859502992743304241046480079913188441671734275786600) * X ^ 3 +
    (89994464160990524440130567365106856188506913076429600) * X ^ 4

def right642 : ℚ[X] :=
    (119100059571077380936101484526265118571373210071303840) * X ^ 0 +
    (-312752852616139360368375549717109684059327576966512508) * X ^ 1 +
    (-447890856313998679993898219449726692378985285867201647) * X ^ 2 +
    (36068349195104681970353066025594362863282008679928493) * X ^ 3 +
    (77749423786100007826665053933282888529743277637658520) * X ^ 4 +
    (-14999077360165087406688427894184476031417818846071600) * X ^ 5

set_option maxHeartbeats 1500000 in
theorem smooth642 : SmoothSix model642.poly := by
  have hd := model642.degree (by decide)
  refine ⟨hd, discriminant (by rw [hd]; decide) ?_⟩
  apply bezout (u := left642) (v := right642) (c := 78965654773915717401469819604681579819292131347121057367040000) (by decide)
  simp [Six.poly, model642, left642, right642, derivative_add, derivative_mul,
    derivative_pow]
  norm_num [map_ofNat]
  ring

theorem noInfinity642 : ¬ ∃ y, On model642.poly (none, y) := by
  apply no_infinity (n := 82342800) (k := 9074) _ (by decide) (by decide)
  rw [Six.top]
  norm_num [model642]

end
end Ufc
