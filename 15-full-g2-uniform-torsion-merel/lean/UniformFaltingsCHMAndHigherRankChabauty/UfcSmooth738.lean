import UniformFaltingsCHMAndHigherRankChabauty.UfcModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc
open Polynomial
noncomputable section

def model738 : Six := ⟨743425, -16144220, 60026500, 172162750, 40133975, -46160230, 6838225⟩

def left738 : ℚ[X] :=
    (298707179180932180565759074483490898083354330) * X ^ 0 +
    (768755792754631240469731402112304993041978700) * X ^ 1 +
    (278595221149765351128317059399569621963480750) * X ^ 2 +
    (-102857178671465142369471357479960220845505800) * X ^ 3 +
    (5783417012460039164091295026756986316675900) * X ^ 4

def right738 : ℚ[X] :=
    (38084367878611847482732216283993574671274017) * X ^ 0 +
    (-118598041562433311354910159361486547951659275) * X ^ 1 +
    (-247876453213558039552101590565055470431056550) * X ^ 2 +
    (-71287541128213966458668322446302061163382725) * X ^ 3 +
    (20631549357661478751493703340175061996309360) * X ^ 4 +
    (-963902835410006527348549171126164386112650) * X ^ 5

set_option maxHeartbeats 1500000 in
theorem smooth738 : SmoothSix model738.poly := by
  have hd := model738.degree (by decide)
  refine ⟨hd, discriminant (by rw [hd]; decide) ?_⟩
  apply bezout (u := left738) (v := right738) (c := 284643719673194999921447715030980821197862645520340) (by decide)
  simp [Six.poly, model738, left738, right738, derivative_add, derivative_mul,
    derivative_pow]
  norm_num [map_ofNat]
  ring

theorem noInfinity738 : ¬ ∃ y, On model738.poly (none, y) := by
  apply no_infinity (n := 743425) (k := 862) _ (by decide) (by decide)
  rw [Six.top]
  norm_num [model738]

end
end Ufc
