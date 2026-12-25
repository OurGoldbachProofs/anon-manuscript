import TwistCompatibility.Genus2.Family.AddedPlace
import TwistCompatibility.Genus2.Family.PencilRows

namespace TwistCompatibility.Genus2.Curves.CurveF.Decoupled

def extended : Curve :=
  {model with lead := 193 * model.lead, active := model.active ++ [193], old := model.old ++ [193]}

/-- In the Hensel certificates at the old finite places choose t so that
193 = t² + 4pk. The point's x coordinate is unchanged. -/
def liftPoint (p : Nat) (w : Point) : Point :=
  let (t,k) : Int × Int :=
    if p == 2 then (1,24) else if p == 3 then (1,16)
    else if p == 7 then (9,4) else (21,-2)
  { w with a := t*w.a, c := t*w.c, k := 193*w.k + k*w.c^2 }

def attached : List Chart :=
  [AddedPlace.roots extended 1 193, AddedPlace.roots extended 5 193,
   ⟨193,193,
     [⟨2,1,17177,193,178,-7057⟩,⟨9,1,16791,193,174,353727⟩,
      ⟨10,1,193,193,2,480863⟩,⟨12,1,11773,193,122,759863⟩], [1,2,4,8]⟩,
   ⟨193,965,
     [⟨3,1,10615,193,110,-48925⟩,⟨5,1,16212,193,168,139608⟩,
      ⟨6,1,14861,193,154,385847⟩,⟨8,1,2123,193,22,1208903⟩], [1,2,4,8]⟩]

def table : List Chart :=
  charts.map (fun c => {c with pts := c.pts.map (liftPoint c.p)}) ++ attached

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem table_check :
    cover extended table = true ∧
    table.all (fun c => (Pullback.places extended.old).contains c.p &&
      AddedPlace.basisCheck extended c) = true ∧
    Pullback.complete extended = true := by
  decide +kernel

theorem graph_check : Pencil.endpoints table 193 [0,0,0,0] [0,0,0,0] = true := by
  decide +kernel

theorem square_codes : 193 % 8 = 1 ∧
    (Pullback.sources model.old).map (scalar 193) = [0,0,0,0,0] ∧
    (Pullback.places model.old).map (fun p => scalar p 193) = [0,0,0,0,0] ∧
    (model.roots.all fun a => model.roots.all fun b => a == b || scalar 193 (a-b) == 0) = true ∧
    scalar 193 model.lead = 0 := by
  decide +kernel

def lastRows (i : Fin 2) : List Nat :=
  (localRows table 193 i.val).map (project extended.active 193)

theorem projected :
    lastRows 0 = [0,0,0,0] ∧ lastRows 1 = [2^20,2^21,2^22,2^23] := by
  decide +kernel

/-- No extra column appears in an old equation. -/
theorem old_equations :
    ((Pullback.places model.active).all fun p =>
      (List.range (codes p)).all fun i =>
        (localRows table p i).map (project extended.active p) ==
        (localRows charts p i).map (project model.active p)) = true := by
  decide +kernel

def exceptionalList : List Nat := [7,8,8,7,8,6,7,6,4,4]

theorem exceptional_check :
    ((2 :: extended.old).all fun p =>
      wholeCheck extended table p && wholeCheck extended table (-(p:Int))) = true ∧
    exceptions extended table = exceptionalList := by
  decide +kernel

end TwistCompatibility.Genus2.Curves.CurveF.Decoupled
