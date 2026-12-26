import Poisson.Gaussian
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.ReversePower

def cost (x c h lo hi root : ℚ) (en vals : List ℕ) (charge gain : ℕ) : Bool :=
  let p := c*c
  let a := h-1
  let b := (2-h)/2
  let m := if h = 1 then 24 else 16
  let fee := (if h = 1 then b else 2*b*b/h) * root *
    (vals.zipIdx.map (fun u => (u.1 : ℚ) * Gaussian.series m u.2)).sum / 10^18
  let energy := fun i => ((en[i]?.getD 0 : ℕ) : ℚ) / 10^18
  let g := energy 0 + hi*a*energy 2
  let u := energy 1 + lo*a*(a*energy 3+energy 4)
  let margin := (2*x/(1+2*x)-1/10^10)*(u-fee)-g-1/10^14
  decide (0 < x ∧ 1/5 < p ∧ p < 1 ∧ 0 < c ∧
      h = max 1 (2-1/x) ∧ h < 4/3 ∧
      en.length = 5 ∧ vals.length = m+1 ∧ 0 < fee ∧
      (if h = 1 then Gaussian.upper b (p+1/2) root
        else (2*b/h)^2 < 1/2 ∧ Gaussian.upper b p root) ∧
      (if hi = 0 then lo = 0 ∧ energy 2 = 0 ∧ energy 3 = 0 ∧ energy 4 = 0
        else Gaussian.lower a p lo ∧ Gaussian.upper a p hi) ∧
      (charge:ℚ) ≤ fee*10^12 ∧ fee*10^12 < (charge+1:ℚ) ∧
      (gain:ℚ) ≤ margin*10^12 ∧ margin*10^12 < (gain+1:ℚ) ∧ 0 < gain)

theorem mixed : cost (832019/2000000) (47/100) (1) (0) (0) (606718833211743971/1000000000000000000)
    [3557071541541176894, 7894021436187326320, 0, 0, 0] [165853900700392065, 53420380677223816, 19239854787508871, 7441238982456026, 3018715027908596, 1266457043452287, 544605103288072, 238639267118781, 106123600432541, 47756795495137, 21701281299751, 9941728395162, 4585879432144, 2127845317033, 992364737521, 464876415516, 218629507307, 103179531989, 48846177485, 23189045368, 11036543596, 5264777043, 2516724234, 1205377721, 578329050]
    61718746458 1092623 = true := by decide +kernel

theorem even : cost (1397779/1000000) (77/100) (1795558/1397779) (0) (0) (271805866768647837/500000000000000000)
    [1008850527996416349, 1376531231701813363, 0, 0, 0] [61323823507006015, 2758115356363207, 293132800793698, 42605736998996, 7335456015407, 1405821811237, 290157690790, 63235974647, 14367261300, 3373378112, 813431802, 200508447, 50346691, 12842399, 3320584, 868789, 229680]
    6804213682 166030 = true := by decide +kernel

theorem dual : cost (82199/62500) (69/100) (101898/82199) (506543698824799121/1000000000000000000) (253271849412399561/500000000000000000) (631001132100592801/1000000000000000000)
    [1392134176916410859, 1897280703036072793, 289784783902310441, 394593864349089120, 610779916742941802] [85394643934390485, 4814961156749685, 636803854436311, 114651135850454, 24379688058196, 5758784344270, 1462730739969, 391824637820, 109309545045, 31486968930, 9307726462, 2810773242, 864132935, 269739476, 85309217, 27289305, 8817134]
    12960785429 2594865 = true := by decide +kernel

#print axioms mixed
#print axioms even
#print axioms dual
end Poisson.ReversePower
