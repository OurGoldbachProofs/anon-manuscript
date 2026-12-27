import TranscendentalK3AndEtaleBrauerObstructions.TkePowerJx
import TranscendentalK3AndEtaleBrauerObstructions.TkePowerJy
import TranscendentalK3AndEtaleBrauerObstructions.TkePowerJz
import TranscendentalK3AndEtaleBrauerObstructions.TkePowerUx
import TranscendentalK3AndEtaleBrauerObstructions.TkePowerUy
import TranscendentalK3AndEtaleBrauerObstructions.TkePowerUz
import TranscendentalK3AndEtaleBrauerObstructions.TkeBaseD
import TranscendentalK3AndEtaleBrauerObstructions.TkeBaseA
import TranscendentalK3AndEtaleBrauerObstructions.TkeBaseB
import TranscendentalK3AndEtaleBrauerObstructions.TkeBaseC

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Sextic

open MvPolynomial
variable {R : Type*} [CommRing R]

theorem vanishJ {K : Type*} [Field K] [CharZero K] {x y z : K}
    (h0 : dx x y z = 0) (h1 : dy x y z = 0) (h2 : dz x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_,?_,?_⟩
  · have e := certJx x y z
    norm_num [h0,h1,h2] at e
    exact e
  · have e := certJy x y z
    norm_num [h0,h1,h2] at e
    exact e
  · have e := certJz x y z
    norm_num [h0,h1,h2] at e
    exact e

theorem vanishD {K : Type*} [Field K] [CharZero K] {x y z : K}
    (h0 : qa x y z = 0) (h1 : qb x y z = 0) (h2 : qc x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_,?_,?_⟩
  · have e := certDx x y z
    norm_num [h0,h1,h2] at e
    exact e
  · have e := certDy x y z
    norm_num [h0,h1,h2] at e
    exact e
  · have e := certDz x y z
    norm_num [h0,h1,h2] at e
    exact e

theorem vanishA {K : Type*} [Field K] [CharZero K] {x y z : K}
    (h0 : qb x y z = 0) (h1 : qc x y z = 0) (h2 : qd x y z = 0) (h3 : qe x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_,?_,?_⟩
  · have e := certAx x y z
    norm_num [h0,h1,h2,h3] at e
    exact e
  · have e := certAy x y z
    norm_num [h0,h1,h2,h3] at e
    exact e
  · have e := certAz x y z
    norm_num [h0,h1,h2,h3] at e
    exact e

theorem vanishB {K : Type*} [Field K] [CharZero K] {x y z : K}
    (h0 : qa x y z = 0) (h1 : qc x y z = 0) (h2 : qd x y z = 0) (h3 : qf x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_,?_,?_⟩
  · have e := certBx x y z
    norm_num [h0,h1,h2,h3] at e
    exact e
  · have e := certBy x y z
    norm_num [h0,h1,h2,h3] at e
    exact e
  · have e := certBz x y z
    norm_num [h0,h1,h2,h3] at e
    exact e

theorem vanishC {K : Type*} [Field K] [CharZero K] {x y z : K}
    (h0 : qa x y z = 0) (h1 : qb x y z = 0) (h2 : qe x y z = 0) (h3 : qf x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_,?_,?_⟩
  · have e := certCx x y z
    norm_num [h0,h1,h2,h3] at e
    exact e
  · have e := certCy x y z
    norm_num [h0,h1,h2,h3] at e
    exact e
  · have e := certCz x y z
    norm_num [h0,h1,h2,h3] at e
    exact e

theorem vanishU {K : Type*} [Field K] [CharZero K] {x y z : K}
    (h0 : ab x y z = 0) (h1 : ac x y z = 0) (h2 : bc x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_,?_,?_⟩
  · have e := certUx x y z
    norm_num [h0,h1,h2] at e
    exact e
  · have e := certUy x y z
    norm_num [h0,h1,h2] at e
    exact e
  · have e := certUz x y z
    norm_num [h0,h1,h2] at e
    exact e


end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
end
