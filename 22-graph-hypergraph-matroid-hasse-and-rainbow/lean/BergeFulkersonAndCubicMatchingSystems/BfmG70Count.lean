import BergeFulkersonAndCubicMatchingSystems.BfmG70Profiles
import BergeFulkersonAndCubicMatchingSystems.BfmFractional

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace G70

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev ExpandedEdge := Flower.Tri.Line (Fin 70) (Fin 105)

def category (v : Fin 70) : Fin 5 :=
  let j := v.val % 35
  if j < 16 then 0 else if j < 22 then 1 else if j < 28 then 2 else if j < 34 then 3 else 4

def triple : Fin 5 → Star (Fin 8) := ![(1,2,4),(3,4,0),(5,2,0),(6,1,0),(7,0,0)]

def cell : ExpandedEdge → Fin 23
  | .inl e => ⟨(symbol e).val, by omega⟩
  | .inr (v,i) => ⟨8 + 3 * (category v).val + i.val, by omega⟩

def freq : Fin 23 → Nat :=
  ![20,22,22,6,22,6,6,1,32,32,32,12,12,12,12,12,12,12,12,12,2,2,2]

theorem frequencies : ∀ i, (Finset.univ.filter (fun e => cell e = i)).card = freq i := by
  decide +kernel

theorem edgeCount : Fintype.card ExpandedEdge = 315 := by decide +kernel

theorem weightLoss (x : Nat) :
    (∑ i : Fin 23, freq i * Profiles.off x i.val) = Profiles.loss x := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
    Finset.sum_empty, freq, Matrix.cons_val_zero, Matrix.cons_val_succ, Profiles.loss,
    Profiles.missing, Nat.reduceAdd]
  omega

theorem lossCount (x : Nat) :
    (∑ e : ExpandedEdge, Profiles.off x (cell e).val) = Profiles.loss x := by
  rw [← weightLoss, ← Finset.sum_fiberwise Finset.univ cell]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e => cell e = i), Profiles.off x i.val := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    _ = _ := by rw [Finset.sum_const, frequencies, smul_eq_mul]

end G70

end Bfm
