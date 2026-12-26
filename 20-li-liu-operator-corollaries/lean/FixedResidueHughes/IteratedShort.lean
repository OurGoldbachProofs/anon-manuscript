import FixedResidueHughes.CurveSteps

namespace FixedResidueHughes

/- The variables are exponents scaled by ten million. The bounds are
simultaneous for all allowed common factors and rounded blocks. -/
set_option maxHeartbeats 7500000 in
theorem iteratedShort (ρ f z g xa xb xd xf xh xi : ℚ)
    (hr : 1957210 ≤ ρ) (hr' : ρ ≤ 1957220)
    (hz : 0 ≤ z) (hf : 3*z ≤ f) (hg : 0 ≤ g) (hs : f/3+g ≤ 191171)
    (hxa : 2553400 ≤ xa) (hxau : xa ≤ 2553420)
    (hxb : 2171050 ≤ xb) (hxbu : xb ≤ 2171070)
    (hxd : 1406200 ≤ xd) (hxdu : xd ≤ 1406220)
    (hxf : 1069200 ≤ xf) (hxfu : xf ≤ 1069220)
    (hxh : 608000 ≤ xh) (hxhu : xh ≤ 608020)
    (hxi : 544000 ≤ xi) (hxiu : xi ≤ 544020) :
    let ma := 5489300+2*ρ-z-2*g
    let ta := 2*ρ-978600+f-z-2*g
    let sa := 191171-f/3-g
    let mb := ma-xa
    let tb := ta
    let sb := 2*sa
    let mc := mb-xb
    let tc := tb
    let sc := 2*sb
    let md := mc
    let td := mc-tc
    let sd := sc+mc/2-tc
    let me := md-xd
    let te := td
    let se := 2*sd
    let mf := me
    let tf := me-te
    let sf := se+me/2-te
    let mg := mf-xf
    let tg := tf
    let sg := 2*sf
    let mh := mg
    let th := mg-tg
    let sh := sg+mg/2-tg
    let mi := mh-xh
    let ti := th
    let si := 2*sh
    let mj := mi-xi
    let tj := ti
    let sj := 2*si
    ρ+733950-2500000 < 191171 ∧ z+2*g+382342 < xa ∧
    xa+2*sa < ta ∧ xa < ma
    ∧ xb+2*sb < tb ∧ xb < mb
    ∧ 2*sc < mc
    ∧ xd+2*sd < td ∧ xd < md
    ∧ 2*se < me
    ∧ xf+2*sf < tf ∧ xf < mf
    ∧ 2*sg < mg
    ∧ xh+2*sh < th ∧ xh < mh
    ∧ xi+2*si < ti ∧ xi < mi
    ∧ 2*sj < mj ∧ mj/2+sj < tj := by
  dsimp only
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
