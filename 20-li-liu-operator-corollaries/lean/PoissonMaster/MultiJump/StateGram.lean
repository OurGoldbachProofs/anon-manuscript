import PoissonMaster.MultiJump.Products
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Events.Sep

def common : ℤ := 631496250000000000000000 * 10^18
def entry (table : MatrixRows) (i : ℕ) : ℤ :=
  (table[i/64]!)[i%64]!

def offsets : List ℕ := restricted.map fun (_,i) => shifts[i]!
def unpacked (x : ℕ) : ℕ × ℕ × ℤ :=
  let v := (List.range 64).map fun i => (x >>> (75*i)) % 2^75
  let view := fun (r : List ℕ) => (r.zipIdx.map fun (a,i) => a <<< (160*i)).sum
  (view v, view v.reverse, (2^74:ℤ)*(v.sum:ℤ))

def inner (r s : ℕ × ℕ × ℤ) : ℤ :=
  let d : ℕ := ((r.1*s.2.1) >>> 10080) % 2^160
  (d:ℤ) - r.2.2 - s.2.2 + 64*2^148

def strictGram (table : MatrixRows) (tape : List ℕ) : Bool :=
  let rows := offsets.zip (tape.map unpacked)
  rows.length == 64 && rows.zipIdx.all fun ((i,r),n) =>
    (rows.take (n+1)).all fun (j,s) =>
      decide ((entry table (i+j) - inner r s - (if i=j then 10^26 else 0)).natAbs < 10^22)

theorem digitBounds :
    64*(2^75-1:ℕ)^2 < 2^160 ∧
    160*63 = 10080 ∧ 64*10^22 < 10^26 ∧
    offsets.length = 64 ∧ (offsets.zipIdx.all fun (s,i) => !(offsets.take i).contains s) = true :=
  by decide +kernel

end PoissonMaster.MultiJump.Events.Sep
