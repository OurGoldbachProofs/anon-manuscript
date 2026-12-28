module
public import QuarticDelPezzoTwoGroupClosure.QdtWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {K : Type} [Field K] [CharZero K]

/-- Five integral Bézout certificates, valid over any field of characteristic zero. -/
theorem simple_5 (y : K)
    (h : y^5 - 14*y^4 + 45*y^3 + 20*y^2 - 196*y + 144 = 0) :
    5*y^4 - 56*y^3 + 135*y^2 + 40*y - 196 ≠ 0 := by
  intro k
  have e : (-348560*y^3 + 3294357*y^2 - 3850587*y - 8128708) *
      (y^5 - 14*y^4 + 45*y^3 + 20*y^2 - 196*y + 144) +
      (69712*y^4 - 854065*y^3 + 1683605*y^2 + 3947560*y - 6625512) *
      (5*y^4 - 56*y^3 + 135*y^2 + 40*y - 196) = (128066400 : K) := by ring
  rw [h,k,mul_zero,mul_zero,zero_add] at e
  norm_num at e

theorem simple_7 (y : K)
    (h : y^5 - 16*y^4 + 47*y^3 + 28*y^2 - 204*y + 144 = 0) :
    5*y^4 - 64*y^3 + 141*y^2 + 56*y - 204 ≠ 0 := by
  intro k
  have e : (-1881515*y^3 + 20534992*y^2 - 15029463*y - 42987320) *
      (y^5 - 16*y^4 + 47*y^3 + 28*y^2 - 204*y + 144) +
      (376303*y^4 - 5311168*y^3 + 7809413*y^2 + 23531572*y - 32227320) *
      (5*y^4 - 64*y^3 + 141*y^2 + 56*y - 204) = (384199200 : K) := by ring
  rw [h,k,mul_zero,mul_zero,zero_add] at e
  norm_num at e

theorem simple_18 (y : K)
    (h : y^5 + 32*y^4 + 310*y^3 + 1128*y^2 + 1544*y + 576 = 0) :
    5*y^4 + 128*y^3 + 930*y^2 + 2256*y + 1544 ≠ 0 := by
  intro k
  have e : (-484213205*y^3 - 11256611758*y^2 - 63994243126*y - 76147645108) *
      (y^5 + 32*y^4 + 310*y^3 + 1128*y^2 + 1544*y + 576) +
      (96842641*y^4 + 2871115254*y^3 + 23349100858*y^2 + 56481294244*y + 29798550432) *
      (5*y^4 + 128*y^3 + 930*y^2 + 2256*y + 1544) = (2147918284800 : K) := by ring
  rw [h,k,mul_zero,mul_zero,zero_add] at e
  norm_num at e

theorem simple_80 (y : K)
    (h : y^5 + 24*y^4 + 127*y^3 + 238*y^2 + 162*y + 36 = 0) :
    5*y^4 + 96*y^3 + 381*y^2 + 476*y + 162 ≠ 0 := by
  intro k
  have e : (-1509995*y^3 - 28142079*y^2 - 99249204*y - 88320614) *
      (y^5 + 24*y^4 + 127*y^3 + 238*y^2 + 162*y + 36) +
      (301999*y^4 + 7078011*y^3 + 34375558*y^2 + 52639414*y + 19649844) *
      (5*y^4 + 96*y^3 + 381*y^2 + 476*y + 162) = (3732624 : K) := by ring
  rw [h,k,mul_zero,mul_zero,zero_add] at e
  norm_num at e

theorem simple_154 (y : K)
    (h : y^5 - 2*y^4 - 2*y + 4 = 0) :
    5*y^4 - 8*y^3 - 2 ≠ 0 := by
  intro k
  have e : (-145*y^3 + 12*y^2 + 52*y + 160) *
      (y^5 - 2*y^4 - 2*y + 4) +
      (29*y^4 - 14*y^3 - 28*y^2 - 56*y - 72) *
      (5*y^4 - 8*y^3 - 2) = (784 : K) := by ring
  rw [h,k,mul_zero,mul_zero,zero_add] at e
  norm_num at e


end Qdt
