import BergeFulkersonAndCubicMatchingSystems.BfmRowSound
import BergeFulkersonAndCubicMatchingSystems.BfmArmTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

/-- Start on the vertical chord of W. The two colours at each of
    the last three vertices determine the remaining colour. -/
def checkW (x : Nat) : Bool :=
  eachPair 4 (steps x) fun a b =>
  eachPair 4 (steps x) fun c d =>
  eachPair 4 (steps a) fun l t =>
  eachPair 4 (steps b) fun r q =>
  eachPair 4 (steps l) fun m u =>
  finish m r fun v =>
  finish c u fun y =>
  finish d v fun z =>
  inRow 2 (fourPole t q) y z

def checkF (g : Nat) : Bool :=
  eachPair 4 (steps g) fun t b =>
  allBelow 15 fun l =>
  eachPair 2 (fourPole l t) fun r s =>
  eachPair 2 (fourPole l b) fun u v =>
  inRow 11 (arm g r u) s v

def checkRing (g : Nat) : Bool :=
  eachPair 4 (steps g) fun h i =>
  allBelow 15 fun r =>
  allBelow 15 fun u =>
  eachPair 11 (arm g r u) fun s v =>
  eachPair 11 (arm h s v) fun t w =>
  !(inRow 11 (arm i t w) r u)

theorem restrictW {x a b c d l t r q m u v y z : Nat}
    (ok : checkW x = true)
    (h1 : Line x a b) (h6 : Line x c d)
    (h0 : Line a l t) (h2 : Line b r q)
    (h3 : Line l m u) (h4 : Line m r v)
    (h5 : Line c u y) (h7 : Line d v z) :
    inRow 2 (fourPole t q) y z = true := by
  unfold checkW at ok
  have e := applyPair h1.2 ok
  have f := applyPair h6.2 e
  have j := applyPair h0.2 f
  have k := applyPair h2.2 j
  have w := applyPair h3.2 k
  exact finishAt h7 (finishAt h5 (finishAt h4 w))

theorem restrictF {g t b l r s u v : Nat}
    (ok : checkF g = true) (mid : Line g t b) (hl : l < 15)
    (upper : inRow 2 (fourPole l t) r s = true)
    (lower : inRow 2 (fourPole l b) u v = true) :
    inRow 11 (arm g r u) s v = true := by
  unfold checkF at ok
  exact applyPair (f := fun j k => inRow 11 (arm g r j) s k) lower (applyPair upper (applyBelow hl (applyPair mid.2 ok)))

theorem excludeRing {g h i r u s v t w : Nat}
    (ok : checkRing g = true) (mid : Line g h i) (hr : r < 15) (hu : u < 15)
    (a : inRow 11 (arm g r u) s v = true)
    (b : inRow 11 (arm h s v) t w = true)
    (c : inRow 11 (arm i t w) r u = true) : False := by
  unfold checkRing at ok
  have ne := applyPair b (applyPair a (applyBelow hu (applyBelow hr (applyPair mid.2 ok))))
  rw [c] at ne
  contradiction

end Bfm
