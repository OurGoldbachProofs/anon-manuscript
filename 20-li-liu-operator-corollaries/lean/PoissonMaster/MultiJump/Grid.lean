import PoissonMaster.MultiJump.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Grid

def lane : ℕ := 2^72
def atLane (z i : ℕ) : ℤ := ((z >>> (72*i)) % lane : ℕ) - (2^71:ℤ)

structure Cell where
  lo : ℚ
  hi : ℚ
  len : ℕ
  base : ℕ
  score : ℕ
  err : ℕ
  variance : ℕ

def fits (c : Cell) : Bool :=
  [c.base,c.score,c.err,c.variance].all fun z => decide (z < lane^c.len)

/-- Floor each signed Bernstein ordinate before adding the four terms. -/
def budget (fee reserve : ℚ) (c : Cell) : Bool :=
  let rate := 1/reserve
  let den : ℤ := fee.den * rate.den
  let fi : ℤ := fee.num * rate.den
  let ri : ℤ := rate.num * fee.den
  fits c && decide (c.lo < c.hi ∧ 0 < c.len) && (List.range c.len).all fun i =>
    decide (0 ≤ (atLane c.base i + atLane c.score i)*den +
      atLane c.err i*fi + atLane c.variance i*ri)

def cover (a b : ℚ) (cells : List Cell) : Bool :=
  let ans := cells.foldl (fun (v : ℚ × Bool) c =>
    (c.hi, v.2 && decide (v.1 = c.lo ∧ c.lo < c.hi))) (a,true)
  ans.2 && decide (ans.1 = b)

def above (c : Cell) : Bool :=
  fits c && decide (0 < c.len) && (List.range c.len).all fun i =>
    decide (0 < atLane c.base i ∧ 0 < atLane c.score i)

def check (L low τ d k : ℚ) (dual : Bool) (lam x h : ℚ)
    (prices bands cells : List Cell) : Bool :=
  let A := h-1
  let z : ℚ := if k = 2 then 9/4 else 1367/1000
  let ρ := 1/(low-1/2)
  let fee := (1+1/d)*ρ
  let reserve := L-τ-(1+d)*ρ/4
  let charge := fun b => (h-b)*L ≤ 4*τ*(L-z*b)*(L-z*A)
  decide (1/2 < low ∧ low ≤ L ∧ 0 < d ∧ 0 ≤ τ ∧ 0 < reserve ∧ 0 < fee ∧
    1 < L ∧ L+2/10^9 < lam ∧ x = 1/(2*(lam-1)) ∧ h = max 1 (2-1/x) ∧
    1 ≤ h ∧ h < 3/2 ∧ z*h/2 < L ∧
    (if k = 2 then h = 1 ∧ dual = false ∧ charge A ∧ charge (h/2) else
      k = 1 ∧ (if dual then charge A ∧ charge (h/2) else True))) &&
  cover 0 1 prices && cover A (h/2) bands && cover 0 1 cells &&
  prices.all above && bands.all above && cells.all (budget fee reserve)

theorem comparison :
    (5000/12027:ℚ) < 416/1000 ∧ (416/1000:ℚ) < 3125/7512 ∧
    (5000/3583:ℚ) < 100000/71559 ∧ (500/381:ℚ) < 50000/38031 ∧
    (1:ℚ)+1/(2*(1367/1000)) < 1367/1000 ∧
    (4/10^18:ℚ) = (2/10^9:ℚ)^2 := by decide +kernel
end PoissonMaster.MultiJump.Grid
