import Init
namespace GraphMatroidFrontier
namespace Tensor
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

-- Each bit is one ordered input word, least significant slot first.
structure Vec where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def det (u v w x y : Vec) : Nat :=
  let ma := u.a
  let mb := u.b
  let mc := u.c
  let md := u.d
  let me := u.e
  let mab := ((mb &&& v.a) ^^^ (ma &&& v.b))
  let mac := ((mc &&& v.a) ^^^ (ma &&& v.c))
  let mad := ((md &&& v.a) ^^^ (ma &&& v.d))
  let mae := ((me &&& v.a) ^^^ (ma &&& v.e))
  let mbc := ((mc &&& v.b) ^^^ (mb &&& v.c))
  let mbd := ((md &&& v.b) ^^^ (mb &&& v.d))
  let mbe := ((me &&& v.b) ^^^ (mb &&& v.e))
  let mcd := ((md &&& v.c) ^^^ (mc &&& v.d))
  let mce := ((me &&& v.c) ^^^ (mc &&& v.e))
  let mde := ((me &&& v.d) ^^^ (md &&& v.e))
  let mabc := ((mbc &&& w.a) ^^^ ((mac &&& w.b) ^^^ (mab &&& w.c)))
  let mabd := ((mbd &&& w.a) ^^^ ((mad &&& w.b) ^^^ (mab &&& w.d)))
  let mabe := ((mbe &&& w.a) ^^^ ((mae &&& w.b) ^^^ (mab &&& w.e)))
  let macd := ((mcd &&& w.a) ^^^ ((mad &&& w.c) ^^^ (mac &&& w.d)))
  let mace := ((mce &&& w.a) ^^^ ((mae &&& w.c) ^^^ (mac &&& w.e)))
  let made := ((mde &&& w.a) ^^^ ((mae &&& w.d) ^^^ (mad &&& w.e)))
  let mbcd := ((mcd &&& w.b) ^^^ ((mbd &&& w.c) ^^^ (mbc &&& w.d)))
  let mbce := ((mce &&& w.b) ^^^ ((mbe &&& w.c) ^^^ (mbc &&& w.e)))
  let mbde := ((mde &&& w.b) ^^^ ((mbe &&& w.d) ^^^ (mbd &&& w.e)))
  let mcde := ((mde &&& w.c) ^^^ ((mce &&& w.d) ^^^ (mcd &&& w.e)))
  let mabcd := (((mbcd &&& x.a) ^^^ (macd &&& x.b)) ^^^ ((mabd &&& x.c) ^^^ (mabc &&& x.d)))
  let mabce := (((mbce &&& x.a) ^^^ (mace &&& x.b)) ^^^ ((mabe &&& x.c) ^^^ (mabc &&& x.e)))
  let mabde := (((mbde &&& x.a) ^^^ (made &&& x.b)) ^^^ ((mabe &&& x.d) ^^^ (mabd &&& x.e)))
  let macde := (((mcde &&& x.a) ^^^ (made &&& x.c)) ^^^ ((mace &&& x.d) ^^^ (macd &&& x.e)))
  let mbcde := (((mcde &&& x.b) ^^^ (mbde &&& x.c)) ^^^ ((mbce &&& x.d) ^^^ (mbcd &&& x.e)))
  let mabcde := (((mbcde &&& y.a) ^^^ (macde &&& y.b)) ^^^ ((mabde &&& y.c) ^^^ ((mabce &&& y.d) ^^^ (mabcd &&& y.e))))
  mabcde

def repeatWord (x n step : Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => x ||| (repeatWord x k step <<< step)

def slot (d : Nat) : Vec :=
  let x := repeatWord ((1 <<< d) - 1) (625 / d) (5*d)
  ⟨x,x <<< d,x <<< (2*d),x <<< (3*d),x <<< (4*d)⟩

def target := det (slot 1) (slot 5) (slot 25) (slot 125) (slot 625)

-- Alternating forms for planes (2,4,1,23,8), third basis (1,2,4,16,31).
def r00 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r01 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r02 (v : Vec) : Vec := ⟨0, 0, 0, v.e, v.d⟩
def r03 (v : Vec) : Vec := ⟨0, 0, v.d, v.c, 0⟩
def r04 (v : Vec) : Vec := ⟨0, 0, (v.d ^^^ v.e), (v.c ^^^ v.e), (v.c ^^^ v.d)⟩
def r10 (v : Vec) : Vec := ⟨0, 0, 0, v.e, v.d⟩
def r11 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r12 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r13 (v : Vec) : Vec := ⟨v.d, 0, 0, v.a, 0⟩
def r14 (v : Vec) : Vec := ⟨(v.d ^^^ v.e), 0, 0, (v.a ^^^ v.e), (v.a ^^^ v.d)⟩
def r20 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r21 (v : Vec) : Vec := ⟨0, 0, 0, v.e, v.d⟩
def r22 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r23 (v : Vec) : Vec := ⟨0, v.d, 0, v.b, 0⟩
def r24 (v : Vec) : Vec := ⟨0, (v.d ^^^ v.e), 0, (v.b ^^^ v.e), (v.b ^^^ v.d)⟩
def r30 (v : Vec) : Vec := ⟨0, (v.c ^^^ v.e), (v.b ^^^ v.e), 0, (v.b ^^^ v.c)⟩
def r31 (v : Vec) : Vec := ⟨(v.c ^^^ v.e), 0, (v.a ^^^ v.e), 0, (v.a ^^^ v.c)⟩
def r32 (v : Vec) : Vec := ⟨(v.b ^^^ v.e), (v.a ^^^ v.e), 0, 0, (v.a ^^^ v.b)⟩
def r33 (v : Vec) : Vec := ⟨(v.b ^^^ v.c), (v.a ^^^ v.c), (v.a ^^^ v.b), 0, 0⟩
def r34 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r40 (v : Vec) : Vec := ⟨0, v.c, v.b, 0, 0⟩
def r41 (v : Vec) : Vec := ⟨v.c, 0, v.a, 0, 0⟩
def r42 (v : Vec) : Vec := ⟨v.b, v.a, 0, 0, 0⟩
def r43 (_v : Vec) : Vec := ⟨0, 0, 0, 0, 0⟩
def r44 (v : Vec) : Vec := ⟨(v.b ^^^ v.c), (v.a ^^^ v.c), (v.a ^^^ v.b), 0, 0⟩

def batch0 :=
  det (r02 (slot 1)) (r10 (slot 5)) (r23 (slot 25)) (r31 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r23 (slot 25)) (r44 (slot 125)) (r31 (slot 625)) ^^^
  det (r02 (slot 1)) (r23 (slot 5)) (r44 (slot 25)) (r10 (slot 125)) (r31 (slot 625)) ^^^
  det (r02 (slot 1)) (r23 (slot 5)) (r31 (slot 25)) (r44 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r23 (slot 5)) (r44 (slot 25)) (r31 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r23 (slot 25)) (r44 (slot 125)) (r10 (slot 625)) ^^^
  det (r44 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r23 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r44 (slot 125)) (r23 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r44 (slot 25)) (r10 (slot 125)) (r23 (slot 625)) ^^^
  det (r44 (slot 1)) (r02 (slot 5)) (r31 (slot 25)) (r23 (slot 125)) (r10 (slot 625))

def batch1 :=
  det (r31 (slot 1)) (r44 (slot 5)) (r02 (slot 25)) (r10 (slot 125)) (r23 (slot 625)) ^^^
  det (r44 (slot 1)) (r31 (slot 5)) (r02 (slot 25)) (r23 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r33 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r10 (slot 5)) (r41 (slot 25)) (r33 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r10 (slot 25)) (r33 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r10 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r10 (slot 25)) (r33 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r33 (slot 25)) (r10 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r10 (slot 125)) (r33 (slot 625))

def batch2 :=
  det (r02 (slot 1)) (r41 (slot 5)) (r24 (slot 25)) (r10 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r41 (slot 25)) (r10 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r33 (slot 25)) (r10 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r33 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r24 (slot 25)) (r33 (slot 125)) (r10 (slot 625)) ^^^
  det (r33 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r24 (slot 125)) (r41 (slot 625)) ^^^
  det (r41 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r24 (slot 125)) (r33 (slot 625)) ^^^
  det (r33 (slot 1)) (r02 (slot 5)) (r10 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r33 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r10 (slot 125)) (r41 (slot 625))

def batch3 :=
  det (r33 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r10 (slot 125)) (r24 (slot 625)) ^^^
  det (r33 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r10 (slot 625)) ^^^
  det (r33 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r10 (slot 625)) ^^^
  det (r41 (slot 1)) (r02 (slot 5)) (r33 (slot 25)) (r24 (slot 125)) (r10 (slot 625)) ^^^
  det (r41 (slot 1)) (r33 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r10 (slot 625)) ^^^
  det (r02 (slot 1)) (r13 (slot 5)) (r21 (slot 25)) (r30 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r21 (slot 5)) (r13 (slot 25)) (r30 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r13 (slot 25)) (r21 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r44 (slot 5)) (r13 (slot 25)) (r21 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r13 (slot 25)) (r44 (slot 125)) (r21 (slot 625))

def batch4 :=
  det (r02 (slot 1)) (r44 (slot 5)) (r13 (slot 25)) (r30 (slot 125)) (r21 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r21 (slot 25)) (r13 (slot 125)) (r44 (slot 625)) ^^^
  det (r02 (slot 1)) (r21 (slot 5)) (r30 (slot 25)) (r44 (slot 125)) (r13 (slot 625)) ^^^
  det (r30 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r21 (slot 125)) (r44 (slot 625)) ^^^
  det (r44 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r21 (slot 125)) (r30 (slot 625)) ^^^
  det (r30 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r44 (slot 125)) (r21 (slot 625)) ^^^
  det (r44 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r30 (slot 125)) (r21 (slot 625)) ^^^
  det (r30 (slot 1)) (r44 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r21 (slot 625)) ^^^
  det (r44 (slot 1)) (r30 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r21 (slot 625)) ^^^
  det (r30 (slot 1)) (r44 (slot 5)) (r02 (slot 25)) (r21 (slot 125)) (r13 (slot 625))

def batch5 :=
  det (r44 (slot 1)) (r30 (slot 5)) (r02 (slot 25)) (r21 (slot 125)) (r13 (slot 625)) ^^^
  det (r02 (slot 1)) (r13 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r13 (slot 5)) (r30 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r13 (slot 25)) (r41 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r13 (slot 25)) (r24 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r13 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r13 (slot 25)) (r30 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r30 (slot 25)) (r13 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r13 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r24 (slot 25)) (r13 (slot 125)) (r30 (slot 625))

def batch6 :=
  det (r02 (slot 1)) (r30 (slot 5)) (r41 (slot 25)) (r13 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r30 (slot 25)) (r13 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r30 (slot 125)) (r13 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r13 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r30 (slot 25)) (r24 (slot 125)) (r41 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r30 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r30 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r41 (slot 125)) (r30 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r30 (slot 25)) (r13 (slot 125)) (r41 (slot 625))

def batch7 :=
  det (r30 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r13 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r30 (slot 125)) (r13 (slot 625)) ^^^
  det (r41 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r30 (slot 125)) (r13 (slot 625)) ^^^
  det (r30 (slot 1)) (r02 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r41 (slot 1)) (r02 (slot 5)) (r30 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r30 (slot 125)) (r41 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r41 (slot 125)) (r30 (slot 625)) ^^^
  det (r13 (slot 1)) (r30 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r41 (slot 625)) ^^^
  det (r13 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r30 (slot 625)) ^^^
  det (r13 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r30 (slot 125)) (r24 (slot 625))

def batch8 :=
  det (r24 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r41 (slot 125)) (r30 (slot 625)) ^^^
  det (r30 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r41 (slot 625)) ^^^
  det (r41 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r30 (slot 625)) ^^^
  det (r30 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r41 (slot 125)) (r24 (slot 625)) ^^^
  det (r41 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r30 (slot 625)) ^^^
  det (r24 (slot 1)) (r30 (slot 5)) (r02 (slot 25)) (r41 (slot 125)) (r13 (slot 625)) ^^^
  det (r24 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r30 (slot 125)) (r13 (slot 625)) ^^^
  det (r30 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r41 (slot 125)) (r13 (slot 625)) ^^^
  det (r30 (slot 1)) (r41 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r30 (slot 25)) (r02 (slot 125)) (r41 (slot 625))

def batch9 :=
  det (r13 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r02 (slot 125)) (r30 (slot 625)) ^^^
  det (r13 (slot 1)) (r30 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r41 (slot 625)) ^^^
  det (r13 (slot 1)) (r41 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r30 (slot 625)) ^^^
  det (r13 (slot 1)) (r41 (slot 5)) (r30 (slot 25)) (r02 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r13 (slot 5)) (r30 (slot 25)) (r02 (slot 125)) (r41 (slot 625)) ^^^
  det (r41 (slot 1)) (r13 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r30 (slot 625)) ^^^
  det (r30 (slot 1)) (r13 (slot 5)) (r41 (slot 25)) (r02 (slot 125)) (r24 (slot 625)) ^^^
  det (r41 (slot 1)) (r13 (slot 5)) (r30 (slot 25)) (r02 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r30 (slot 5)) (r13 (slot 25)) (r02 (slot 125)) (r41 (slot 625)) ^^^
  det (r24 (slot 1)) (r41 (slot 5)) (r13 (slot 25)) (r02 (slot 125)) (r30 (slot 625))

def batch10 :=
  det (r41 (slot 1)) (r30 (slot 5)) (r13 (slot 25)) (r02 (slot 125)) (r24 (slot 625)) ^^^
  det (r30 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r02 (slot 125)) (r13 (slot 625)) ^^^
  det (r41 (slot 1)) (r24 (slot 5)) (r30 (slot 25)) (r02 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r30 (slot 125)) (r02 (slot 625)) ^^^
  det (r13 (slot 1)) (r41 (slot 5)) (r24 (slot 25)) (r30 (slot 125)) (r02 (slot 625)) ^^^
  det (r13 (slot 1)) (r30 (slot 5)) (r41 (slot 25)) (r24 (slot 125)) (r02 (slot 625)) ^^^
  det (r24 (slot 1)) (r13 (slot 5)) (r41 (slot 25)) (r30 (slot 125)) (r02 (slot 625)) ^^^
  det (r30 (slot 1)) (r13 (slot 5)) (r24 (slot 25)) (r41 (slot 125)) (r02 (slot 625)) ^^^
  det (r24 (slot 1)) (r30 (slot 5)) (r41 (slot 25)) (r13 (slot 125)) (r02 (slot 625)) ^^^
  det (r24 (slot 1)) (r41 (slot 5)) (r30 (slot 25)) (r13 (slot 125)) (r02 (slot 625))

def batch11 :=
  det (r30 (slot 1)) (r24 (slot 5)) (r41 (slot 25)) (r13 (slot 125)) (r02 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r13 (slot 25)) (r31 (slot 125)) (r40 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r13 (slot 25)) (r24 (slot 125)) (r40 (slot 625)) ^^^
  det (r02 (slot 1)) (r40 (slot 5)) (r13 (slot 25)) (r24 (slot 125)) (r31 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r13 (slot 25)) (r40 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r40 (slot 5)) (r13 (slot 25)) (r31 (slot 125)) (r24 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r31 (slot 25)) (r13 (slot 125)) (r40 (slot 625)) ^^^
  det (r02 (slot 1)) (r24 (slot 5)) (r40 (slot 25)) (r13 (slot 125)) (r31 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r24 (slot 25)) (r13 (slot 125)) (r40 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r40 (slot 25)) (r13 (slot 125)) (r24 (slot 625))

def batch12 :=
  det (r02 (slot 1)) (r24 (slot 5)) (r40 (slot 25)) (r31 (slot 125)) (r13 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r40 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r02 (slot 1)) (r40 (slot 5)) (r31 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r31 (slot 25)) (r24 (slot 125)) (r40 (slot 625)) ^^^
  det (r13 (slot 1)) (r02 (slot 5)) (r31 (slot 25)) (r40 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r31 (slot 125)) (r40 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r24 (slot 125)) (r40 (slot 625)) ^^^
  det (r40 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r24 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r13 (slot 25)) (r40 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r02 (slot 5)) (r31 (slot 25)) (r13 (slot 125)) (r40 (slot 625))

def batch13 :=
  det (r24 (slot 1)) (r02 (slot 5)) (r40 (slot 25)) (r13 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r13 (slot 125)) (r40 (slot 625)) ^^^
  det (r40 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r13 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r40 (slot 25)) (r13 (slot 125)) (r24 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r40 (slot 125)) (r13 (slot 625)) ^^^
  det (r40 (slot 1)) (r02 (slot 5)) (r24 (slot 25)) (r31 (slot 125)) (r13 (slot 625)) ^^^
  det (r31 (slot 1)) (r02 (slot 5)) (r40 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r31 (slot 125)) (r40 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r40 (slot 125)) (r31 (slot 625)) ^^^
  det (r13 (slot 1)) (r40 (slot 5)) (r02 (slot 25)) (r31 (slot 125)) (r24 (slot 625))

def batch14 :=
  det (r24 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r31 (slot 125)) (r40 (slot 625)) ^^^
  det (r31 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r40 (slot 125)) (r24 (slot 625)) ^^^
  det (r40 (slot 1)) (r13 (slot 5)) (r02 (slot 25)) (r31 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r40 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r31 (slot 625)) ^^^
  det (r40 (slot 1)) (r24 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r40 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r24 (slot 625)) ^^^
  det (r40 (slot 1)) (r31 (slot 5)) (r02 (slot 25)) (r13 (slot 125)) (r24 (slot 625)) ^^^
  det (r31 (slot 1)) (r40 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r40 (slot 1)) (r31 (slot 5)) (r02 (slot 25)) (r24 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r31 (slot 25)) (r02 (slot 125)) (r40 (slot 625))

def batch15 :=
  det (r13 (slot 1)) (r24 (slot 5)) (r40 (slot 25)) (r02 (slot 125)) (r31 (slot 625)) ^^^
  det (r13 (slot 1)) (r31 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r40 (slot 625)) ^^^
  det (r13 (slot 1)) (r40 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r31 (slot 625)) ^^^
  det (r13 (slot 1)) (r40 (slot 5)) (r31 (slot 25)) (r02 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r13 (slot 5)) (r40 (slot 25)) (r02 (slot 125)) (r31 (slot 625)) ^^^
  det (r31 (slot 1)) (r13 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r40 (slot 625)) ^^^
  det (r40 (slot 1)) (r13 (slot 5)) (r24 (slot 25)) (r02 (slot 125)) (r31 (slot 625)) ^^^
  det (r40 (slot 1)) (r13 (slot 5)) (r31 (slot 25)) (r02 (slot 125)) (r24 (slot 625)) ^^^
  det (r24 (slot 1)) (r31 (slot 5)) (r13 (slot 25)) (r02 (slot 125)) (r40 (slot 625)) ^^^
  det (r31 (slot 1)) (r40 (slot 5)) (r13 (slot 25)) (r02 (slot 125)) (r24 (slot 625))

def batch16 :=
  det (r24 (slot 1)) (r31 (slot 5)) (r40 (slot 25)) (r02 (slot 125)) (r13 (slot 625)) ^^^
  det (r24 (slot 1)) (r40 (slot 5)) (r31 (slot 25)) (r02 (slot 125)) (r13 (slot 625)) ^^^
  det (r31 (slot 1)) (r24 (slot 5)) (r40 (slot 25)) (r02 (slot 125)) (r13 (slot 625)) ^^^
  det (r13 (slot 1)) (r24 (slot 5)) (r40 (slot 25)) (r31 (slot 125)) (r02 (slot 625)) ^^^
  det (r13 (slot 1)) (r31 (slot 5)) (r24 (slot 25)) (r40 (slot 125)) (r02 (slot 625)) ^^^
  det (r13 (slot 1)) (r40 (slot 5)) (r24 (slot 25)) (r31 (slot 125)) (r02 (slot 625)) ^^^
  det (r13 (slot 1)) (r31 (slot 5)) (r40 (slot 25)) (r24 (slot 125)) (r02 (slot 625)) ^^^
  det (r31 (slot 1)) (r13 (slot 5)) (r24 (slot 25)) (r40 (slot 125)) (r02 (slot 625)) ^^^
  det (r40 (slot 1)) (r13 (slot 5)) (r24 (slot 25)) (r31 (slot 125)) (r02 (slot 625)) ^^^
  det (r31 (slot 1)) (r13 (slot 5)) (r40 (slot 25)) (r24 (slot 125)) (r02 (slot 625))

def batch17 :=
  det (r24 (slot 1)) (r31 (slot 5)) (r13 (slot 25)) (r40 (slot 125)) (r02 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r33 (slot 25)) (r21 (slot 125)) (r40 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r33 (slot 25)) (r40 (slot 125)) (r21 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r40 (slot 25)) (r33 (slot 125)) (r21 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r14 (slot 25)) (r21 (slot 125)) (r40 (slot 625)) ^^^
  det (r02 (slot 1)) (r40 (slot 5)) (r14 (slot 25)) (r21 (slot 125)) (r33 (slot 625)) ^^^
  det (r02 (slot 1)) (r33 (slot 5)) (r14 (slot 25)) (r40 (slot 125)) (r21 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r23 (slot 25)) (r30 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r23 (slot 25)) (r41 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r30 (slot 25)) (r23 (slot 125)) (r41 (slot 625))

def batch18 :=
  det (r02 (slot 1)) (r14 (slot 5)) (r41 (slot 25)) (r23 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r30 (slot 25)) (r41 (slot 125)) (r23 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r14 (slot 25)) (r23 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r23 (slot 5)) (r30 (slot 25)) (r14 (slot 125)) (r41 (slot 625)) ^^^
  det (r02 (slot 1)) (r23 (slot 5)) (r41 (slot 25)) (r14 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r23 (slot 25)) (r14 (slot 125)) (r30 (slot 625)) ^^^
  det (r02 (slot 1)) (r30 (slot 5)) (r41 (slot 25)) (r14 (slot 125)) (r23 (slot 625)) ^^^
  det (r02 (slot 1)) (r41 (slot 5)) (r30 (slot 25)) (r14 (slot 125)) (r23 (slot 625)) ^^^
  det (r02 (slot 1)) (r23 (slot 5)) (r30 (slot 25)) (r41 (slot 125)) (r14 (slot 625)) ^^^
  det (r02 (slot 1)) (r14 (slot 5)) (r23 (slot 25)) (r40 (slot 125)) (r31 (slot 625))

def batch19 :=
  det (r02 (slot 1)) (r14 (slot 5)) (r31 (slot 25)) (r40 (slot 125)) (r23 (slot 625)) ^^^
  det (r02 (slot 1)) (r23 (slot 5)) (r14 (slot 25)) (r31 (slot 125)) (r40 (slot 625)) ^^^
  det (r02 (slot 1)) (r31 (slot 5)) (r14 (slot 25)) (r23 (slot 125)) (r40 (slot 625))

theorem exceptional : ((((batch0 ^^^ batch1) ^^^ (batch2 ^^^ (batch3 ^^^ batch4))) ^^^ ((batch5 ^^^ batch6) ^^^ (batch7 ^^^ (batch8 ^^^ batch9)))) ^^^ (((batch10 ^^^ batch11) ^^^ (batch12 ^^^ (batch13 ^^^ batch14))) ^^^ ((batch15 ^^^ batch16) ^^^ (batch17 ^^^ (batch18 ^^^ batch19))))) = target := by decide +kernel

end Tensor
end GraphMatroidFrontier
