import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace TriangleTest

-- The slots have width 160, with twelve columns and twelve rows.
def radix : Nat := 2^160
def flags : Nat := (radix^144-1)/(radix-1)*(radix/2)
def side (a b c : Int) : Int :=
  a^7*(b+c-a)^2*((b+c-a)^2-b*c)

def check (h weight : Nat) (late : Bool) : Bool :=
  let x := Int.ofNat radix
  let y := x^12
  let s := if late then 47 else 0
  let a := 400*(1+x)*(1+y)
  let b := a + ((if late then 1 else 0)+4*x)*(s+Int.ofNat h*y)
  let c := a + 4*(1+x)*(s+Int.ofNat h*y)
  let k := if late then 73 else 100
  let t := Int.ofNat weight
  let z := -(k*t*side a b c + 100*t*side b c a + 100*k*side c a b)
  ((z+Int.ofNat flags).toNat &&& flags) == flags

theorem first : check 47 100 false = true := by decide +kernel
theorem second : check 60 73 false && check 60 73 true := by decide +kernel
theorem third : check 70 48 false && check 70 48 true := by decide +kernel
theorem fourth : check 78 29 false && check 78 29 true := by decide +kernel
end TriangleTest

#print axioms TriangleTest.first
#print axioms TriangleTest.second
#print axioms TriangleTest.third
#print axioms TriangleTest.fourth
