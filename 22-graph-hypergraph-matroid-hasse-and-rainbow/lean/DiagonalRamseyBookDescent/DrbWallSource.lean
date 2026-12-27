import Mathlib
import DiagonalRamseyBookDescent.DrbWallArithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

noncomputable def wallSampled (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 1/8 then wallCubicValue r
    (-61090055507460918976039449172519762049492647128243749833042465096792042572402877659844516535295667090340817501045658339335269/174052484081584622896745946495897583386091030607122303009861731155831513276967189249357750000000000000000000000000000000000000) else
  if r = 1/4 then wallCubicValue r
    (-503590676526579109819878747174562144073343674089782566195167010894398673431008097/1691790145273044316646322039698742189432917830000000000000000000000000000000000000) else
  if r = 3/8 then wallCubicValue r
    (-19291490507760428984956103140590542799927255836154954087148404806730199698859996496957811640744811081324222010689070905407/71233269274654588203527564616926710182716468827231531241525518690718244195655814077000000000000000000000000000000000000000) else
  if r = 1/2 then wallCubicValue r
    (-140317129591172377689080489005852014736014154096481273862759350938315808468997/556509916208247317988802222237771511620187500000000000000000000000000000000000) else
  if r = 5/8 then wallCubicValue r
    (-129951672517778447086656972479433503662494869378094283494243079614096608886259/556509916208247317988802222237771511620187500000000000000000000000000000000000) else
  if r = 3/4 then wallCubicValue r
    (-872482929982776279060972704115384392571722858998898930393247982985350959859/4079355095662085454974849787207434469000000000000000000000000000000000000000) else
  if r = 7/8 then wallCubicValue r
    (-56607767207216678282582107169791797867144613850085305185061046711156740608901/293713566887670152758189184678935281768000000000000000000000000000000000000000) else
  if r = 1 then wallCubicValue r
    (-33884864569119165490709/200000000000000000000000) else
  g r

theorem wallSource1 (g : ℝ → ℝ) : 44/125 ≤ wallSampled g (1/8) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 23551/200000) (b := 1035509/500000)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

theorem wallSource2 (g : ℝ → ℝ) : 141/250 ≤ wallSampled g (1/4) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 111523/500000) (b := 1382547/1000000)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

theorem wallSource3 (g : ℝ → ℝ) : 73/100 ≤ wallSampled g (3/8) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 63651/200000) (b := 122369/125000)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

theorem wallSource4 (g : ℝ → ℝ) : 869/1000 ≤ wallSampled g (1/2) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 50643/125000) (b := 692209/1000000)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

theorem wallSource5 (g : ℝ → ℝ) : 991/1000 ≤ wallSampled g (5/8) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 485047/1000000) (b := 117393/250000)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

theorem wallSource6 (g : ℝ → ℝ) : 551/500 ≤ wallSampled g (3/4) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 139751/250000) (b := 1797/6250)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

theorem wallSource7 (g : ℝ → ℝ) : 301/250 ≤ wallSampled g (7/8) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 627837/1000000) (b := 16687/125000)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

theorem wallSource8 (g : ℝ → ℝ) : 1299/1000 ≤ wallSampled g (1) := by
  norm_num [wallSampled]
  apply wallCubicBound (a := 692209/1000000) (b := 0)
  · norm_num
  · norm_num
  · apply wallLogWitness <;> norm_num
  · apply wallLogWitness <;> norm_num
  · norm_num

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallSource1
#print axioms DiagonalRamseyBookDescent.wallSource2
#print axioms DiagonalRamseyBookDescent.wallSource3
#print axioms DiagonalRamseyBookDescent.wallSource4
#print axioms DiagonalRamseyBookDescent.wallSource5
#print axioms DiagonalRamseyBookDescent.wallSource6
#print axioms DiagonalRamseyBookDescent.wallSource7
#print axioms DiagonalRamseyBookDescent.wallSource8
