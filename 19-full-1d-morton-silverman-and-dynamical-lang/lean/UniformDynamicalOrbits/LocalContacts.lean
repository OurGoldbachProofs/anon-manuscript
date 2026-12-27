import Mathlib
import UniformDynamicalOrbits.Obstructions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.LocalContacts

/-- Reduction at a good place is equivariant under the map. -/
def GoodReduction {X Y : Type*} (f : X → X) (g : Y → Y) (red : X → Y) : Prop :=
  ∀ x, red (f x) = g (red x)

theorem reductionIterate {X Y : Type*} {f : X → X} {g : Y → Y} {red : X → Y}
    (h : GoodReduction f g red) (x : X) (i : ℕ) : red (f^[i] x) = g^[i] (red x) := by
  induction i with
  | zero => rfl
  | succ i hi => rw [Function.iterate_succ_apply', h, hi, Function.iterate_succ_apply']

theorem shortReturn {X Y : Type*} {f : X → X} {g : Y → Y} {red : X → Y}
    (h : GoodReduction f g red) {a P : X} {i j : ℕ}
    (first : red (f^[i] a) = red P) (last : red (f^[j+i] a) = red P) :
    red (f^[j] P) = red P := by
  rw [Function.iterate_add_apply, reductionIterate h, first] at last
  rwa [reductionIterate h]

theorem avoidCycle {X Y : Type*} {f : X → X} {g : Y → Y} {red : X → Y}
    (h : GoodReduction f g red) {a P R : X} {i j : ℕ}
    (first : red (f^[i] a) = red P) (branch : red (f^[j+i] a) = red R)
    (sep : ∀ l : ℕ, red R ≠ red (f^[l] P)) : False := by
  rw [Function.iterate_add_apply, reductionIterate h, first] at branch
  exact sep j (branch.symm.trans (reductionIterate h _ _).symm)

theorem firstArrival {X Y : Type*} {f : X → X} {g : Y → Y} {red : X → Y}
    (h : GoodReduction f g red) {a P R : X} {i k j : ℕ}
    (branch : red (f^[i] a) = red R)
    (sep : ∀ l < k, red (f^[l] R) ≠ red P) (hj : j < k) :
    red (f^[j+i] a) ≠ red P := by
  rw [Function.iterate_add_apply, reductionIterate h, branch, ← reductionIterate h]
  exact sep _ hj

theorem simpleDescent {V W : Type*} (below : W → V) (e : W → ℕ)
    (ord : V → ℕ) (ord' : W → ℕ) (law : ∀ w, ord' w = e w * ord (below w))
    (w : W) (simple : ord' w = 1) : ord (below w) = 1 := by
  rw [law] at simple
  apply Nat.eq_one_of_dvd_one
  exact ⟨e w, by rw [mul_comm]; exact simple.symm⟩

theorem freshTransfer {V W : Type*} (below : W → V)
    {p : ℕ → V → Prop} {q : ℕ → W → Prop}
    (law : ∀ i w, q i w ↔ p i (below w)) {n : ℕ} {w : W}
    (fresh : Obstructions.Fresh q n w) : Obstructions.Fresh p n (below w) :=
  ⟨(law _ _).mp fresh.1, fun i hi hp => fresh.2 i hi ((law _ _).mpr hp)⟩

theorem freshLift {V W : Type*} (below : W → V) (onto : Function.Surjective below)
    {p : ℕ → V → Prop} {q : ℕ → W → Prop}
    (law : ∀ i w, q i w ↔ p i (below w)) {n : ℕ} {v : V}
    (fresh : Obstructions.Fresh p n v) : ∃ w, below w = v ∧ Obstructions.Fresh q n w := by
  obtain ⟨w, rfl⟩ := onto v
  exact ⟨w, rfl, (law _ _).mpr fresh.1,
    fun i hi h => fresh.2 i hi ((law _ _).mp h)⟩

theorem simpleProduct {e t a b : ℕ} (law : b = e*t*a) (hm : b = 1) :
    e = 1 ∧ t = 1 ∧ a = 1 := by
  rw [law] at hm
  have ha : a = 1 := Nat.eq_one_of_dvd_one ⟨e*t, by rw [mul_comm]; exact hm.symm⟩
  rw [ha, mul_one] at hm
  exact ⟨Nat.eq_one_of_dvd_one ⟨t, hm.symm⟩,
    Nat.eq_one_of_dvd_one ⟨e, by rw [mul_comm]; exact hm.symm⟩, ha⟩

end UniformDynamicalOrbits.LocalContacts

#print axioms UniformDynamicalOrbits.LocalContacts.reductionIterate
#print axioms UniformDynamicalOrbits.LocalContacts.shortReturn
#print axioms UniformDynamicalOrbits.LocalContacts.avoidCycle
#print axioms UniformDynamicalOrbits.LocalContacts.firstArrival
#print axioms UniformDynamicalOrbits.LocalContacts.simpleDescent
#print axioms UniformDynamicalOrbits.LocalContacts.freshTransfer
#print axioms UniformDynamicalOrbits.LocalContacts.freshLift
#print axioms UniformDynamicalOrbits.LocalContacts.simpleProduct
