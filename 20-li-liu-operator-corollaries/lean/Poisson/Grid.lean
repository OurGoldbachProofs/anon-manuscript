import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.Grid

/-- End values of an affine lower bound on the discount. -/
def discount (dual : Bool) (h U e a b x step q : ℚ) : ℚ × ℚ :=
  let r := 1-b
  let v := max (x-step) (h-r)
  if v < x then
    let t := x-v
    let vol := t*((r-x)*(r-h+x)-t*(h/2-x)-t^2/3)
    let M := if dual then U-e*(a+v) else U-e*(r-x)^2
    let R := if dual then U-e*(a+h-x) else U-e*(r-h+v)^2
    let z := if dual then x else v
    let den := M*R-(r-v)*(r-h+v)*q^2/4
    let c := q*(1-q*((1-a-z)/M+(1-a-h+z)/R)/4)/den
    let d := q^2*(1/M+1/R)/(4*den)
    (c*(vol+t*(2*r-h)*(b-a)),(c+d*(b-a))*vol)
  else (0,0)

def check (dual : Bool) (L h k low δ τ cap e target : ℚ) (qs ms : List ℕ) : Bool :=
  let U := if dual then L+e else L
  let A := h-1
  let z : ℚ := if k = 2 then 9/4 else 1367/1000
  let D := 1/low-1/U+cap*(3/2-h)/(2*low*U)
  let E := cap/(4*low*U)
  let p := max 0 (U-k-δ-1/(2*U))
  let step : ℚ := (2-h)/(2*(qs.length:ℚ))
  let pts : List (ℚ × ℚ) := qs.zipIdx.map fun (v,i) =>
    (h-1+step*((i:ℕ)+1:ℕ),((v:ℕ):ℚ)/10000)
  let N : ℚ := ms.length
  let ok := pts.all fun (x,q) => decide (0 < q ∧ q ≤ cap ∧ q^2*x*(h-x) ≤ 1)
  let res := ms.zipIdx.reverse.foldl (fun (acc : ℚ × Bool) (m₀,i) =>
    let a : ℚ := ((i:ℕ):ℚ)/N
    let b : ℚ := ((i:ℚ)+1)/N
    let m : ℚ := ((m₀:ℕ):ℚ)/1000000
    let g := pts.foldl (fun (v : ℚ × ℚ) (x,q) =>
      let w := discount dual h U e a b x step q
      (v.1+w.1,v.2+w.2)) (0,0)
    let gap : ℚ → ℚ := fun s =>
      let fee := if dual then max 0 (A-s)/(4*(L-z*A)) else 0
      (L-k-δ-fee)*(1-s)^2+(L-m)*s*(1-s)-acc.1-((1-s)^2-(1-b)^2)/(2*m)
    let r := p/(4*N^2)+1/10^8
    (acc.1 + ((1-a)^2-(1-b)^2)/(2*m),acc.2 &&
      decide (low ≤ m ∧ m ≤ (if dual then U-e*b else U-e*(1-a)^2) ∧
        r < gap a + g.1 ∧ (if b = 1 then
          (p = 0 ∨ (m ≤ L ∧ 1/(2*m) ≤ L-k-δ)) ∧ 0 = gap b + g.2
          else r < gap b + g.2)))) (0,true)
  let charge := fun d => (h-d)*L ≤ 4*τ*(L-z*d)*(L-z*A)
  ok && res.2 && decide (1 < N ∧ 0 < step ∧ 1 ≤ h ∧ h < 3/2 ∧
    1/2 < low ∧ low ≤ U-e ∧ e ≥ 0 ∧ cap*(2-h) < 2*low ∧ 0 < δ ∧ 0 ≤ τ ∧
    D^2+D*E+4*E^2/15 < 192*δ*(L-τ-1/(4*(low-1/2))) ∧
    1 < L ∧ L+2/10^6 < L+1/10^5 ∧ target = 1/(2*(L+1/10^5-1)) ∧
    2-1/target ≤ h ∧ L > z*h/2 ∧
    (if k = 2 then (h = 1 ∧ charge A ∧ charge (h/2)) else
      k = 1 ∧ (if dual then charge A ∧ charge (h/2) else True)))

def p : ℚ := 49/100
def loss : ℚ := (11/5)*p*(7/10)^3*(3/5)*6/(12*p*(1+p)*(2+p)*(3+p))

theorem obstruction : (3/10:ℚ)*(11/5)^2 > 1 ∧ (3/5:ℚ)^100 > (7/20)^49 ∧
    2*(1+7/10)/(p+2)-loss*p*(1+p) > 27/20 ∧
    (1:ℚ)+1/(2*(1367/1000)) < 1367/1000 ∧
    (4/10^12:ℚ) = (2/10^6:ℚ)^2 ∧
    (1000/2409:ℚ) < 5000/12027 ∧ (25/18:ℚ) < 5000/3583 ∧
    (500/403:ℚ) < 500/381 := by decide +kernel
#print axioms obstruction
end Poisson.Grid
