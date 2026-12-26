import TwistCompatibility.Genus2.Family.GlobalParity

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison

local notation "𝔹" => ZMod 2
abbrev Scalar := Fin 3 → 𝔹

def readout (w : Place) (x : Local w) (a : Fin 4) : Scalar :=
  fun k => if h : 4*k.val+a.val < 2*w.h then x ⟨_,h⟩ else 0

def epsilon : Place → 𝔹
  | .three _ | .eleven _ => 1
  | .fresh z => if z.val.testBit 0 then 1 else 0
  | _ => 0

def hilb (w : Place) (x y : Scalar) : 𝔹 :=
  match w with
  | .real _ => x 0 * y 0
  | .dyadic _ => x 0 * y 0 + (x 0 + x 1) * y 2 + x 2 * (y 0 + y 1)
  | _ => x 0 * y 1 + x 1 * y 0 + epsilon w * x 1 * y 1

def column (p j : ℕ) : Scalar := fun k => digit p j k.val

def oldLocation : Place → ℕ
  | .real _ => 0
  | .dyadic _ => 2
  | .three _ => 3
  | .five _ => 5
  | .eleven _ => 11
  | .sixtyOne _ => 61
  | .fresh _ => 0

def generator (w : Place) (j : ℕ) : Scalar :=
  match w with
  | .fresh z =>
    let t := if j = 0 then 0 else if j = 2 then 1 else if j = 3 then 2 else
      if j = 5 then 3 else if j = 11 then 4 else 5
    ![if z.val.testBit t then 1 else 0,0,0]
  | _ => column (oldLocation w) j

def correction (w : Place) : Scalar :=
  generator w 0 + generator w 2 + generator w 3 + generator w 5 + generator w 61

def quad (w : Place) (x : Local w) : 𝔹 :=
  let v := readout w x
  hilb w (v 0) (v 1) + hilb w (v 0) (v 2) + hilb w (v 0) (v 3) +
  hilb w (v 1) (v 2) + hilb w (v 1) (v 3) + hilb w (v 2) (v 3) +
  hilb w (v 0) (generator w 0) + hilb w (v 2) (correction w)

def imageMap (d : ℤ) (S : Finset ℕ) :=
  LinearMap.pi fun p : ↥S =>
    let w := signature d p.val
    let c := fun j : ↥S => digit p.val j.val
    (localize w c 3 8).coprod (localize w c 1 4)

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
