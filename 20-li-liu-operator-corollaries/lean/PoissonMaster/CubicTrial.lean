import PoissonMaster.Kernel
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
namespace PoissonMaster

/-- A degree-three term in the squared-jump sum gives strict room below
the seven-place decimal 0.4189514. -/
def cubicTape : List Term :=
  block 0 0 [1000000000,1039769359,-5093516729,4872713721,-7209663396,
    10155610391,-2905612200,-2028995838] ++
  block 1 0 [-767929138,9354866452,-4016510747,-17207491528,13385852498] ++
  block 0 1 [-8371380,-12952777,-93194359,-14035006] ++
  block 2 0 [-13495842741,28149600583,-15652985589] ++
  block 1 1 [-7170825,29204695] ++ block 0 2 [-7056645,-47337692] ++
  block 3 0 [426520607]

def cubicBand : ℚ := 83790276/183790276-1/10000000000
def cubicMargin : ℚ :=
  surplus (42706/100000) 2 cubicBand [50,-35,72]
    [0,0,50*87,-35*87-50*109,72*87+35*109+50*72,-72*109-35*72,72*72] cubicTape

theorem cubicTest :
    let x : ℚ := 41895138/100000000
    0 < cubicBand ∧ cubicBand < 2*x/(1+2*x) ∧ x < 4189514/10000000 ∧
    0 < cubicMargin := by decide +kernel

end PoissonMaster
