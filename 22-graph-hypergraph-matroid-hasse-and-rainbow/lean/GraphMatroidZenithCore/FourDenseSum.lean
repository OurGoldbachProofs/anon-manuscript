import GraphMatroidZenithCore.FourDenseTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def fDenseSum : List (ℕ × Fin 24) :=
  [(1494293,6), (1494293,7), (1595773,2), (1473089,2), (1573129,2),
   (1573129,4), (1573129,6), (1573129,7), (1573129,12), (1573129,18),
   (1527923,2), (1333813,2), (1333813,7), (1541611,2), (1541611,6),
   (1541611,7), (1260181,2), (1252879,0), (1252879,2), (1252879,7),
   (1252879,18), (1166869,2), (1264103,2), (1264103,6), (1102453,0),
   (1102453,6), (1513597,0), (1513597,2), (1513597,6), (1513597,7),
   (1513597,18), (1321307,2), (1321307,6), (1258997,2), (1172567,6),
   (1172567,18), (1435123,2), (1173133,0), (1193723,18), (1041073,2),
   (1061749,2), (1061749,4), (1061749,12), (1064503,18)]

def fTurn (B : FBlock ℕ) (i : Fin 24) : FBlock ℕ := fun j k => B (fRow i j) (fRow i k)

theorem fDenseSum_check :
    fConsequence fDenseSum
      (fCross (fVCode fDCode) (fVCode fDCode) ++ fYCode fDCode ++
        fYCode (fTurn fDCode 8) ++ fYCode (fTurn fDCode 12)) = true := by
  decide +kernel

end GraphMatroidZenith
