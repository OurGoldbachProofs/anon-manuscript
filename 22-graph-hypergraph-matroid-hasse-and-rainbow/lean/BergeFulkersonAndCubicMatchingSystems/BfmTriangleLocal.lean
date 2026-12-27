import BergeFulkersonAndCubicMatchingSystems.BfmFlowerOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower

local instance dirAll (p : Dir → Prop) [DecidablePred p] : Decidable (∀ d, p d) :=
  decidable_of_iff (p .z ∧ p .f ∧ p .r)
    ⟨fun ⟨a,b,c⟩ d => by cases d <;> assumption, fun h => ⟨h _, h _, h _⟩⟩

instance legDec (s : Star Dir) : Decidable (Legal s) := by
  unfold Legal One
  infer_instance

instance balDec (d : Fin 6 → Dir) : Decidable (Balanced d) := by
  unfold Balanced Twice
  infer_instance

def hits (s : Star Dir) : Nat :=
  (s.1 == Dir.z).toNat + (s.2.1 == Dir.z).toNat + (s.2.2 == Dir.z).toNat

/-- Internal edges x,y,w run BC,CA,AB respectively. -/
def Triangle (s : Star Dir) (x y w : Dir) : Prop :=
  Legal (s.1, w, turn y) ∧ Legal (s.2.1, x, turn w) ∧ Legal (s.2.2, y, turn x)

theorem triangleOptions : ∀ a b c x y w : Dir, Triangle (a,b,c) x y w →
    (1 ≤ hits (a,b,c) ∧ (hits (a,b,c) = 1 → Legal (a,b,c))) := by
  unfold Triangle
  decide +kernel

theorem triangleRow {s : Star Dir} {x y w : Dir} (h : Triangle s x y w) :
    1 ≤ hits s ∧ (hits s = 1 → Legal s) := triangleOptions _ _ _ _ _ _ h

def count6 (f : Fin 6 → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem fullHits (f : Fin 6 → Nat) (h : ∀ i, 1 ≤ f i) (k : count6 f = 6) :
    ∀ i, f i = 1 := by
  unfold count6 at k
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  have g := h 5
  intro i
  have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases eq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem contractLegal (s : Fin 6 → Star Dir) (x y w : Fin 6 → Dir)
    (ht : ∀ i, Triangle (s i) (x i) (y i) (w i))
    (ha : Balanced (fun i => (s i).1))
    (hb : Balanced (fun i => (s i).2.1))
    (hc : Balanced (fun i => (s i).2.2)) : ∀ i, Legal (s i) := by
  have eq : count6 (fun i => hits (s i)) = 6 := by
    have a := ha.1
    have b := hb.1
    have c := hc.1
    simp only [Twice] at a b c
    simp only [count6, hits]
    omega
  exact fun i => (triangleRow (ht i)).2 (fullHits _ (fun j => (triangleRow (ht j)).1) eq i)

def isD (d x : Dir) := (x == d).toNat

/-- Charge a pair of internal arcs whenever the first port is unused. -/
theorem firstCharge : ∀ d : Dir, d ≠ .z → ∀ a b c x y w : Dir, Triangle (a,b,c) x y w →
    isD d x + 2 * (decide ((a,b,c) = (Dir.z,d,turn d))).toNat ≤ isD d y + isD d w := by
  unfold Triangle
  decide +kernel

end Flower

end Bfm
