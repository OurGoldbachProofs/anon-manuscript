import TwistCompatibility.Genus2.Family.ParityCoordinates
import TwistCompatibility.Genus2.Local.StarUnit

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison

open TwistCompatibility.Genus2.Local.Star (binary_cases)
local notation "𝔹" => ZMod 2

def permitted : Place → Prop
  | .five i | .eleven i | .sixtyOne i => i.val < 2
  | _ => True

theorem readout_plus (w : Place) (x y : Local w) (a : Fin 4) :
    readout w (x+y) a = readout w x a + readout w y a := by
  funext k
  simp only [readout,Pi.add_apply]
  split <;> simp

theorem hilb_plus_first (w : Place) (x y z : Scalar) :
    hilb w (x+y) z = hilb w x z + hilb w y z := by
  cases w <;> simp only [hilb,Pi.add_apply] <;> ring

theorem hilb_plus_second (w : Place) (x y z : Scalar) :
    hilb w x (y+z) = hilb w x y + hilb w x z := by
  cases w <;> simp only [hilb,Pi.add_apply] <;> ring

/-- Polarization of the six off-diagonal terms. The corrections are linear. -/
def offDiagonal (w : Place) (x y : Local w) : 𝔹 :=
  let u := readout w x
  let v := readout w y
  hilb w (u 0) (v 1) + hilb w (u 0) (v 2) + hilb w (u 0) (v 3) +
  hilb w (u 1) (v 2) + hilb w (u 1) (v 3) + hilb w (u 2) (v 3)

def crossTerm (w : Place) (x y : Local w) : 𝔹 :=
  offDiagonal w x y + offDiagonal w y x

theorem cross_plus (w : Place) (x y z : Local w) :
    crossTerm w (x+y) z = crossTerm w x z + crossTerm w y z := by
  simp only [crossTerm,offDiagonal,readout_plus,hilb_plus_first,hilb_plus_second]
  abel

theorem cross_swap (w : Place) (x y : Local w) : crossTerm w x y = crossTerm w y x :=
  add_comm _ _

theorem cross_scale (w : Place) (a : 𝔹) (x y : Local w) :
    crossTerm w (a • x) y = a • crossTerm w x y := by
  rcases binary_cases a with rfl|rfl
  · have h := cross_plus w 0 0 y
    rw [zero_add] at h
    simpa using (add_eq_left.mp h.symm)
  · simp

def localPolar (w : Place) : LinearMap.BilinForm 𝔹 (Local w) :=
  LinearMap.mk₂ 𝔹 (crossTerm w)
    (cross_plus w) (cross_scale w)
    (fun x y z => by rw [cross_swap,cross_plus,cross_swap w y,cross_swap w z])
    (fun a x y => by rw [cross_swap,cross_scale,cross_swap])

theorem local_polarization (w : Place) (x y : Local w) :
    quad w (x+y) = quad w x + quad w y + localPolar w x y := by
  change _ = _ + _ + crossTerm w x y
  simp only [quad,crossTerm,offDiagonal,readout_plus,hilb_plus_first,hilb_plus_second]
  abel

/-- Inverse scalar Hilbert matrix tensored with the involution I+11ᵀ. -/
def dualWord (w : Place) (j : ℕ) : ℕ :=
  let a := [14,13,11,7][j%4]!
  match w with
  | .real _ => a
  | .dyadic _ => if j < 4 then 17*a else if j < 8 then 273*a else 16*a
  | _ => if j < 4 then (if epsilon w = 1 then 17 else 16)*a else a

def dualVector (w : Place) (j : Fin (2*w.h)) : Local w := bits _ (dualWord w j.val)

def dualEntry (t : Fin 128) (i j : Fin 8) : 𝔹 :=
  crossTerm (.fresh t) (Pi.single i 1) (dualVector (.fresh t) j)

theorem only_sign {t u : Fin 128} (e : t.val.testBit 0 = u.val.testBit 0) (i j : Fin 8) :
    dualEntry t i j = dualEntry u i j := by
  simp only [dualEntry,crossTerm,offDiagonal,hilb,epsilon,readout,dualVector,dualWord,Place.h,e]
  rfl

theorem two_signs :
    ∀ i j : Fin 8, dualEntry 0 i j = (Pi.single i 1 : Fin 8 → 𝔹) j ∧
      dualEntry 1 i j = (Pi.single i 1 : Fin 8 → 𝔹) j := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem dual_pairing (w : Place) (i j : Fin (2*w.h)) :
    localPolar w (Pi.single i 1) (dualVector w j) = (Pi.single i 1 : Local w) j := by
  change crossTerm w (Pi.single i 1) (dualVector w j) = _
  cases w <;> rename_i t
  case fresh =>
    change dualEntry t i j = _
    cases ht : t.val.testBit 0 with
    | false => exact (only_sign (u := 0) ht i j).trans (two_signs i j).1
    | true => exact (only_sign (u := 1) ht i j).trans (two_signs i j).2
  all_goals revert t; decide +kernel

theorem separates (w : Place) (x : Local w) (h : ∀ y, localPolar w x y = 0) : x = 0 := by
  funext j
  have ht : (localPolar w).flip (dualVector w j) = LinearMap.proj j := by
    apply (Pi.basisFun 𝔹 _).ext
    intro i
    rw [Pi.basisFun_apply]
    exact dual_pairing w i j
  exact (LinearMap.congr_fun ht x).symm.trans (h (dualVector w j))

theorem polar_nondegenerate (w : Place) : (localPolar w).Nondegenerate :=
  ⟨separates w,fun x h => separates w x fun y => (cross_swap w x y).trans (h y)⟩

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
