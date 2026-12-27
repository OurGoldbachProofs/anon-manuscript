import BergeFulkersonAndCubicMatchingSystems.BfmG70Cuts
import BergeFulkersonAndCubicMatchingSystems.BfmProfileOptimum
import BergeFulkersonAndCubicMatchingSystems.BfmAtlas
import BergeFulkersonAndCubicMatchingSystems.BfmClawBarrier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm


namespace G70

def symbol (e : Fin 105) : Fin 8 :=
  Fin.ofNat 8 ((0x7031181c0e0711880ad085542a1509881c0e070381c50a32145450952148c88950c50a85444a88c >>> (3 * e.val)) % 8)

def input (i : Fin 3) (e : Fin 105) : Bool := Atlas.bit (symbol e).val i.val

def colourClass (i : Fin 3) (e : Fin 105) : Bool :=
  Atlas.bit ((![0x6288a2a188c90a449449454291,0x892519124624a42a2314322462,0x11452444c3112519148a288990c] : Fin 3 → Nat) i) e.val

def kind (v : Fin 70) : Star (Fin 8) :=
  let j := v.val % 35
  if j < 16 then (1,2,4) else if j < 22 then (3,4,0)
  else if j < 28 then (5,2,0) else if j < 34 then (6,1,0) else (7,0,0)

theorem histogram : ∀ v, maps symbol (star v) = kind v := by decide +kernel

theorem threeInputs : ∀ i, Perfect star (input i) := by
  unfold Perfect One
  decide +kernel

theorem partition : Cover 3 star := by
  refine ⟨colourClass, ?_, ?_⟩
  · unfold Perfect One
    decide +kernel
  · decide +kernel

def evalRule (x : Fin 256) (e : Fin 105) : Bool := Atlas.bit x.val (symbol e).val

theorem requiresParity (x : Fin 256) (m : Flower.Tri.Line (Fin 70) (Fin 105) → Bool)
    (hm : Perfect (Flower.Tri.star graph) m) (hx : ∀ e, m (.inl e) = evalRule x e) :
    Profiles.allowed x := by
  have h := Flower.Tri.restrictParity graph hm
  have t (v : Fin 70) :
      (Profiles.flag x (kind v).1.val + Profiles.flag x (kind v).2.1.val +
      Profiles.flag x (kind v).2.2.val) % 2 = 1 := by
    rw [← histogram]
    have u := h v
    have bitEq (e : Fin 105) : (evalRule x e).toNat = Profiles.flag x (symbol e).val := by
      unfold evalRule Atlas.bit Profiles.flag
      have q := Nat.mod_lt (x.val >>> (symbol e).val) (by decide : 0 < 2)
      generalize (x.val >>> (symbol e).val) % 2 = y at *
      have hy : y = 0 ∨ y = 1 := by omega
      rcases hy with rfl | rfl <;> rfl
    simpa only [Maz.degree, weight, hx, bitEq, maps] using! u
  exact ⟨t 0, t 16, t 22, t 28, t 34⟩

theorem unrestrictedCover : Cover 3 (Flower.Tri.inflate graph).star :=
  Flower.Tri.liftCover graph partition

theorem localBarrier :
    Maz.Simple (Flower.Tri.inflate graph) ∧ Maz.Bridgeless (Flower.Tri.inflate graph) ∧
    Flower.Tri.ClawFree (Flower.Tri.inflate graph) ∧ Cover 3 (Flower.Tri.inflate graph).star ∧
    ∀ (m : Fin 4 → Flower.Tri.Line (Fin 70) (Fin 105) → Bool) (x : Fin 4 → Fin 256),
      (∀ i, Perfect (Flower.Tri.star graph) (m i)) →
      (∀ i e, m i (.inl e) = evalRule (x i) e) →
      Profiles.score (x 0) (x 1) (x 2) (x 3) ≤ 299 := by
  refine ⟨Flower.Tri.simple _,Flower.Tri.bridgeless _ bridgeless,
    Flower.Tri.clawFree _,unrestrictedCover,?_⟩
  intro m x hm hx
  have h (i) := requiresParity (x i) (m i) (hm i) (hx i)
  exact Profiles.signatureBound _ _ _ _ (h 0) (h 1) (h 2) (h 3)

end G70

end Bfm
