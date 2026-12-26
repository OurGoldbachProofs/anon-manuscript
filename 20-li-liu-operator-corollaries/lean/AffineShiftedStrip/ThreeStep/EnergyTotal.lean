import AffineShiftedStrip.ThreeStep.EnergyRow0
import AffineShiftedStrip.ThreeStep.EnergyRow1
import AffineShiftedStrip.ThreeStep.EnergyRow2
import AffineShiftedStrip.ThreeStep.EnergyRow3
import AffineShiftedStrip.ThreeStep.EnergyRow4
import AffineShiftedStrip.ThreeStep.EnergyRow5
import AffineShiftedStrip.ThreeStep.EnergyRow6
import AffineShiftedStrip.ThreeStep.EnergyRow7
import AffineShiftedStrip.ThreeStep.EnergyRow8
import AffineShiftedStrip.ThreeStep.EnergyRow9
import AffineShiftedStrip.ThreeStep.EnergyRow10
import AffineShiftedStrip.ThreeStep.EnergyRow11
import AffineShiftedStrip.ThreeStep.EnergyRow12
import AffineShiftedStrip.ThreeStep.EnergyRow13
import AffineShiftedStrip.ThreeStep.EnergyRow14
import AffineShiftedStrip.ThreeStep.EnergyRow15
import AffineShiftedStrip.ThreeStep.EnergyRow16
import AffineShiftedStrip.ThreeStep.EnergyRow17
import AffineShiftedStrip.ThreeStep.EnergyRow18
import AffineShiftedStrip.ThreeStep.EnergyRow19
import AffineShiftedStrip.ThreeStep.EnergyRow20
import AffineShiftedStrip.ThreeStep.EnergyRow21
import AffineShiftedStrip.ThreeStep.EnergyRow22
import AffineShiftedStrip.ThreeStep.EnergyRow23
import AffineShiftedStrip.ThreeStep.EnergyRow24
import AffineShiftedStrip.ThreeStep.EnergyRow25
import AffineShiftedStrip.ThreeStep.EnergyRow26
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace AffineShiftedStrip.ThreeStep.Energy
theorem packed (f : Nat → Nat)
        (h0 : f 0 = 61693673097886762662020557555488748813976707406284935852651)
    (h1 : f 1 = 58714501765749832342716834432514220779869423916477998363243)
    (h2 : f 2 = 58714501765749832342716834432514220779869423916477998363243)
    (h3 : f 3 = 61031635026313625811175041146342796190110776014347664290411)
    (h4 : f 4 = 61031635023539056296554655137565488265500957469219604853355)
    (h5 : f 5 = 61031635023539056296554655137565488265500957469219604853355)
    (h6 : f 6 = 61031635026313625811175041146342796190110776014347664290411)
    (h7 : f 7 = 61031635023539056296554655137565488265500957469219604853355)
    (h8 : f 8 = 61031635023539056296554655137565488265500957469219604853355)
    (h9 : f 9 = 61693673097886762662020557555488748813976707406284935852651)
    (h10 : f 10 = 60783370747999709437465892425750119121212085640271905878635)
    (h11 : f 11 = 61279899301159330291608707355963838353247193207013348405867)
    (h12 : f 12 = 60535106471073077821066936709546096014618304538760177185387)
    (h13 : f 13 = 58714501765749832342716834432514220779869423916477998363243)
    (h14 : f 14 = 60783370747999709437465892425750119121212085640271905878635)
    (h15 : f 15 = 60535106471073077821066936709546096014618304538760177185387)
    (h16 : f 16 = 58714501765749832342716834432514220779869423916477998363243)
    (h17 : f 17 = 60783370747999709437465892425750119121212085640271905878635)
    (h18 : f 18 = 61693673097886762662020557555488748813976707406284935852651)
    (h19 : f 19 = 61279899301159330291608707355963838353247193207013348405867)
    (h20 : f 20 = 60783370747999709437465892425750119121212085640271905878635)
    (h21 : f 21 = 60535106471073077821066936709546096014618304538760177185387)
    (h22 : f 22 = 60783370747999709437465892425750119121212085640271905878635)
    (h23 : f 23 = 58714501765749832342716834432514220779869423916477998363243)
    (h24 : f 24 = 60535106471073077821066936709546096014618304538760177185387)
    (h25 : f 25 = 60783370747999709437465892425750119121212085640271905878635)
    (h26 : f 26 = 58714501765749832342716834432514220779869423916477998363243) :
    ((List.range 27).map f).sum = 1632958289009551987343211898209111892055612166033995386556745 := by
  rw [show List.range 27 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26]
  decide +kernel
theorem all_exact : allCounts = 1632958289009551987343211898209111892055612166033995386556745 :=
  packed row layer0 layer1 layer2 layer3 layer4 layer5 layer6 layer7 layer8 layer9 layer10 layer11 layer12 layer13 layer14 layer15 layer16 layer17 layer18 layer19 layer20 layer21 layer22 layer23 layer24 layer25 layer26
theorem energies :
    (List.range 7).map primitive = [1,0,0,0,2/27,166/729,1538/2187] := by
  have h (i : Nat) : totalAt i = (1632958289009551987343211898209111892055612166033995386556745 >>> (30*i)) % (1 <<< 30) := by
    unfold totalAt
    rw [all_exact]
  change [primitive 0, primitive 1, primitive 2, primitive 3, primitive 4, primitive 5, primitive 6] = _
  simp only [primitive,cumulative,h]
  decide +kernel
end AffineShiftedStrip.ThreeStep.Energy
