import FixedResidueHughes.CurveSteps

namespace FixedResidueHughes

/- The variables are exponents scaled by ten million. The bounds are
simultaneous for all allowed common factors and rounded blocks. -/
set_option maxHeartbeats 7500000 in
theorem iteratedLong (ρ f z g xa xb xc xd xf xg xi xj xk : ℚ)
    (hr : 1383810 ≤ ρ) (hr' : ρ ≤ 1383820)
    (hz : 0 ≤ z) (hf : 3*z ≤ f) (hg : 0 ≤ g) (hs : f/3+g ≤ 27746)
    (hxa : 1520160 ≤ xa) (hxau : xa ≤ 1520180)
    (hxb : 1464640 ≤ xb) (hxbu : xb ≤ 1464660)
    (hxc : 1353620 ≤ xc) (hxcu : xc ≤ 1353640)
    (hxd : 1131640 ≤ xd) (hxdu : xd ≤ 1131660)
    (hxf : 687450 ≤ xf) (hxfu : xf ≤ 687470)
    (hxg : 557550 ≤ xg) (hxgu : xg ≤ 557570)
    (hxi : 297400 ≤ xi) (hxiu : xi ≤ 297420)
    (hxj : 265000 ≤ xj) (hxju : xj ≤ 265020)
    (hxk : 199100 ≤ xk) (hxku : xk ≤ 199120) :
    let ma := 5095950+2*ρ-z-2*g
    let ta := 2*ρ-1191900+f-z-2*g
    let sa := 27746-f/3-g
    let mb := ma-xa
    let tb := ta
    let sb := 2*sa
    let mc := mb-xb
    let tc := tb
    let sc := 2*sb
    let md := mc-xc
    let td := tc
    let sd := 2*sc
    let me := md-xd
    let te := td
    let se := 2*sd
    let mf := me
    let tf := me-te
    let sf := se+me/2-te
    let mg := mf-xf
    let tg := tf
    let sg := 2*sf
    let mh := mg-xg
    let th := tg
    let sh := 2*sg
    let mi := mh
    let ti := mh-th
    let si := sh+mh/2-th
    let mj := mi-xi
    let tj := ti
    let sj := 2*si
    let mk := mj-xj
    let tk := tj
    let sk := 2*sj
    let ml := mk-xk
    let tl := tk
    let sl := 2*sk
    ρ+1143925-2500000 < 27746 ∧ z+2*g+55492 < xa ∧
    xa+2*sa < ta ∧ xa < ma
    ∧ xb+2*sb < tb ∧ xb < mb
    ∧ xc+2*sc < tc ∧ xc < mc
    ∧ xd+2*sd < td ∧ xd < md
    ∧ 2*se < me
    ∧ xf+2*sf < tf ∧ xf < mf
    ∧ xg+2*sg < tg ∧ xg < mg
    ∧ 2*sh < mh
    ∧ xi+2*si < ti ∧ xi < mi
    ∧ xj+2*sj < tj ∧ xj < mj
    ∧ xk+2*sk < tk ∧ xk < mk
    ∧ 2*sl < ml ∧ ml/2+sl < tl := by
  dsimp only
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
