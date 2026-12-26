import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
namespace GegenbauerCore

def fac (n : Nat) := ((List.range n).map (·+1)).foldl (· * ·) 1
def radial (n : Nat) := ((List.range n).map (fun i => 6+2*i)).foldl (· * ·) 1
def choose (n k : Nat) := fac n / (fac k * fac (n-k))
def coef (j i : Nat) : Int :=
  (-1)^(j-i) * (j+i+1:Int) * Int.ofNat (choose (j+i) (j-i) * 4^i)
def scale (j : Nat) := 2^(2*j)*fac j^2*fac (2*j)*radial (2*j)
def denom (a b k : Nat) :=
  2^(a+b-2*k)*fac (a-k)*fac (b-k)*fac (2*k)*radial (a+b)

def contract (j k : Nat) : Int :=
  ((List.range (j+1)).map fun a =>
    ((List.range (j+1)).map fun b =>
      if k ≤ a && k ≤ b then coef j a * coef j b *
        Int.ofNat (fac (2*a) * fac (2*b) * (scale j / denom a b k))
      else 0).sum).sum

def exactDiv (j k : Nat) :=
  (List.range (j+1)).all (fun a => (List.range (j+1)).all fun b =>
    k > a || k > b || (denom a b k > 0 && scale j % denom a b k == 0))

def reproduce (j k : Nat) : Bool :=
  exactDiv j k && (j+1:Int)*contract j k == coef j k * Int.ofNat (scale j)

def harmonic (j k : Nat) : Bool :=
  (2*k+1:Int)*(2*k+2:Int)*coef j (k+1) +
    (2*j*(2*j+4)-2*k*(2*k+4):Int)*coef j k == 0

def valid (j : Nat) : Bool :=
  ((List.range (j+1)).map (coef j)).sum == Int.ofNat (choose (2*j+3) 3) &&
    (List.range j).all (harmonic j) && (List.range (j+1)).all (reproduce j)

theorem degrees : (List.range 7).all valid = true := by decide +kernel

theorem pairing (j k : Nat) (hj : j < 7) (hk : k ≤ j) :
    (j+1:Int)*contract j k = coef j k * Int.ofNat (scale j) := by
  have h := List.all_eq_true.mp degrees j (List.mem_range.mpr hj)
  simp only [valid,Bool.and_eq_true] at h
  have e := List.all_eq_true.mp h.2 k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  simp only [reproduce,Bool.and_eq_true,beq_iff_eq] at e
  exact e.2

end GegenbauerCore

#print axioms GegenbauerCore.degrees
#print axioms GegenbauerCore.pairing
