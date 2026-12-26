import PoissonMaster.MultiPacket.Transfer
import PoissonMaster.MultiPacket.Limits
import PoissonMaster.MultiPacket.Gaussian
import PoissonMaster.MultiPacket.Grid
import PoissonMaster.MultiPacket.MixedGram
import PoissonMaster.MultiPacket.EvenGram
import PoissonMaster.MultiPacket.CoupledGram
import PoissonMaster.MultiPacket.Faces
import PoissonMaster.MultiPacket.SoHalf
import PoissonMaster.MultiPacket.UspHalf
import PoissonMaster.MultiPacket.SoTwo
import PoissonMaster.MultiPacket.UspTwo
import PoissonMaster.MultiPacket.SoThree
import PoissonMaster.MultiPacket.UspThree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace PoissonMaster.MultiPacket

theorem gains :
    0 < Mixed.margin + Mixed.width*Mixed.saving/2 ∧
    0 < Even.margin + Even.width*Even.saving/2 ∧
    0 < Coupled.margin + Coupled.width*Coupled.saving/2 :=
  ⟨Mixed.improved.2.2.2.2, Even.improved.2.2.2.2, Coupled.improved.2.2.2.2⟩

theorem exponents :
    (50/121:ℚ) < 415/1000 ∧ (415/1000:ℚ) < 1000/2409 ∧
    (1000/2409:ℚ) = 1/(2*(4409/2000-1)) ∧
    (1000/2409:ℚ) < Mixed.x ∧ Mixed.x = 418935/10^6 ∧
    Mixed.x < 41894/10^5 ∧ (41894/10^5:ℚ) < 41894594/10^8 ∧
    Even.x = 14573/10^4 ∧ Even.x < 145763/10^5 ∧
    Coupled.x = 13511/10^4 ∧ Coupled.x < 10/7 ∧
    (25/18:ℚ) = 1/(2*(34/25-1)) ∧ 2-(18/25:ℚ) = 32/25 ∧
    (500/403:ℚ) = 1/(2*(1403/1000-1)) ∧ 2-(403/500:ℚ) = 1194/1000 ∧
    500/403 < Coupled.x ∧ 25/18 < Even.x := by
  norm_num [Mixed.x,Even.x,Coupled.x]

theorem proportions :
    (2615000:ℕ) > 2500000 ∧ 2515350 > 2400000 ∧
    12645620 > 12638600 ∧ 12641380 > 12631900 ∧
    16683950 > 16683600 ∧ 16683200 > 16682800 := by decide +kernel

end PoissonMaster.MultiPacket
