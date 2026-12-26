import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
namespace BlockPricing
abbrev Block := List (List Int)

def eliminate (a : Int) (r : List Int) : List Int → List Int
  | [] => []
  | b::v => List.zipWith (fun x y => a*x-b*y) v r

def pivots : Nat → Block → Bool
  | 0,m => m.isEmpty
  | _+1,[] => false
  | _+1,[]::_ => false
  | n+1,(a::r)::t => 0 < a && r.length == n && t.map (·.headD 0) == r &&
      pivots n (t.map (eliminate a r))

def positive (m : Block) :=
  m.all (fun r => r.length == m.length) && pivots m.length m

def cost (m : Block) : Int := (m.headD []).headD 0

def debit : Nat → List Int → Int
  | _,[] => 0
  | i,a::r =>
    (if i%2 == 1 then (i+1:Int)*(i+2:Int)*a else 0) + debit (i+1) r

def price (w : List Int) (fee mass : Int) : Int :=
  (75*10^24 - debit 0 w + fee - 72*mass) * 314159265358^4

def threshold : Int := 152936050498 * 6 * 10^60

def outside (w : List Int) (a b : Int) (m : List Block) : Bool :=
  m.all positive && 0 ≤ a && 0 ≤ b &&
    threshold < price w (2*(a+b)) (cost (m.headD []))

def marked (w : List (List Int)) (a n b : Int) (m : List Block) : Bool :=
  m.all positive && threshold < price (w.headD []) (2*a+n*b) ((m.map cost).sum)

theorem pivotStep (n : Nat) (a : Int) (r : List Int) (t : Block)
    (h : pivots (n+1) ((a::r)::t) = true) :
    0 < a ∧ pivots n (t.map (eliminate a r)) = true := by
  simp only [pivots,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.2⟩
end BlockPricing

#print axioms BlockPricing.pivotStep
