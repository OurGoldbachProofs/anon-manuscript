import BergeFulkersonAndCubicMatchingSystems.BfmFourCycles
import BergeFulkersonAndCubicMatchingSystems.BfmOrientedCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Atlas

/-- Each of the first five fields is a vector of unsigned bytes, least significant first.
The last three fields are bit sets over edge numbers. -/
structure Sample (n m : Nat) where
  fst : Nat
  snd : Nat
  thd : Nat
  src : Nat
  dst : Nat
  omitMask : Fin 6 → Nat
  positive : Fin 6 → Nat
  fourMask : Fin 4 → Nat

variable {n m : Nat} [NeZero n] [NeZero m]

def byte {k : Nat} [NeZero k] (r i : Nat) : Fin k :=
  Fin.ofNat k ((r >>> (8 * i)) % 256)

def bit (r i : Nat) : Bool := (r >>> i) % 2 == 1

def Sample.star (a : Sample n m) (v : Fin n) : Star (Fin m) :=
  (byte a.fst v.val, byte a.snd v.val, byte a.thd v.val)

def Sample.left (a : Sample n m) (e : Fin m) : Fin n := byte a.src e.val

def Sample.right (a : Sample n m) (e : Fin m) : Fin n := byte a.dst e.val

def Sample.dir (a : Sample n m) (i : Fin 6) (e : Fin m) : Flower.Dir :=
  if bit (a.omitMask i) e.val then .z else if bit (a.positive i) e.val then .f else .r

def Sample.four (a : Sample n m) (i : Fin 4) (e : Fin m) := bit (a.fourMask i) e.val

def Check (a : Sample n m) : Prop :=
  (∀ e, a.left e ≠ a.right e ∧ Maz.occurs e (a.star (a.left e)) ∧
      Maz.occurs e (a.star (a.right e))) ∧
  (∀ v, let s := a.star v
        Maz.distinct s ∧ (a.left s.1 = v ∨ a.right s.1 = v) ∧
          (a.left s.2.1 = v ∨ a.right s.2.1 = v) ∧ (a.left s.2.2 = v ∨ a.right s.2.2 = v)) ∧
  (∀ i v, Flower.Legal (Flower.atVertex a.star a.left (a.dir i) v)) ∧
  (∀ e, Flower.Balanced (fun i => a.dir i e)) ∧
  (∀ i, Perfect a.star (a.four i)) ∧ ∀ e, ∃ i, a.four i e = true

instance checkDec (a : Sample n m) : Decidable (Check a) := by
  unfold Check Perfect One Maz.distinct Maz.occurs
  infer_instance

def graph (a : Sample n m) (h : Check a) : Maz.Graph (Fin n) (Fin m) where
  star := a.star
  left := a.left
  right := a.right
  distinctAt := fun v => (h.2.1 v).1
  proper := fun e => (h.1 e).1
  incident := by
    intro v e
    constructor
    · have hv := (h.2.1 v).2
      rintro (rfl | rfl | rfl)
      · exact hv.1
      · exact hv.2.1
      · exact hv.2.2
    · rintro (rfl | rfl)
      · exact (h.1 e).2.1
      · exact (h.1 e).2.2

def Conclusions (a : Sample n m) : Prop :=
  (∃ G : Maz.Graph (Fin n) (Fin m), G.star = a.star ∧ G.left = a.left ∧ G.right = a.right) ∧
  BF a.star ∧ Five a.star ∧ FR a.star ∧ Cover 4 a.star ∧
  Flower.O6C4C a.star a.left ∧ FiveCDC a.star ∧ SixCDC a.star

theorem certify {a : Sample n m} (h : Check a) : Conclusions a := by
  obtain ⟨hv,he,hp,hu⟩ := h.2.2
  have hd : Flower.Directed a.star a.left := ⟨a.dir,hv,he⟩
  have hb := Flower.directedBF hd
  have hc : Cover 4 a.star := ⟨a.four,hp,hu⟩
  have cy := fourToCDC (G := graph a h) hc
  exact ⟨⟨graph a h,rfl,rfl,rfl⟩, hb, bfFive hb, bfFR hb, hc,
    (Flower.orientationIff _ _).mpr hd, cy, fiveToSixCDC cy⟩

end Atlas

end Bfm
