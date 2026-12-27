import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdPromislow
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

def proj : P →* Sheet where
  toFun g := g.s
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ontoSheet : Function.Surjective proj :=
  fun i => ⟨⟨(0,0,0),i⟩, rfl⟩

def latticeMap : Multiplicative Lattice →* P where
  toFun t := ⟨t.toAdd, .e⟩
  map_one' := rfl
  map_mul' t u := (translateMul t.toAdd.1 t.toAdd.2.1 t.toAdd.2.2
    u.toAdd.1 u.toAdd.2.1 u.toAdd.2.2).symm

theorem latticeInj : Function.Injective latticeMap := by
  intro t u h
  exact Multiplicative.toAdd.injective (congrArg P.v h)

theorem exactSheets : latticeMap.range = proj.ker := by
  ext g
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro h
    change g.s = Sheet.e at h
    exact ⟨Multiplicative.ofAdd g.v, by change P.mk g.v .e = g; rw [← h]⟩

theorem turnAction (g : P) (t : Lattice) :
    g * latticeMap (.ofAdd t) = latticeMap (.ofAdd (turn g.s t)) * g := by
  change times g ⟨t,.e⟩ = times ⟨turn g.s t,.e⟩ g
  rcases g with ⟨v,s⟩
  cases s <;> simp [times, compose, turn, twistRight, twistLeft, add_comm]

theorem shiftPower (x y z : ℤ) (n : ℕ) :
    transP x y z ^ n = transP (n*x) (n*y) (n*z) := by
  induction n with
  | zero => simp [show transP 0 0 0 = 1 from rfl]
  | succ n ih => rw [pow_succ, ih, translateMul]; simp [add_mul]

theorem shiftRegular (x y z : ℤ) {n : ℕ} (hn : 0 < n) (h : transP x y z ^ n = 1) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [shiftPower] at h
  change P.mk _ _ = P.mk (0,0,0) .e at h
  simpa [hn.ne'] using h

theorem KzdPromislow.torsionFree (g : P) (n : ℕ) (hn : 0 < n) (h : g ^ n = 1) :
    g = 1 := by
  have h2 : (g ^ 2) ^ n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
  rcases g with ⟨⟨x,y,z⟩,s⟩
  cases s with
  | e =>
    obtain ⟨rfl,rfl,rfl⟩ := shiftRegular x y z hn h
    rfl
  | a =>
    have eq : P.mk (x,y,z) .a ^ 2 = transP (x+x+1) 0 0 := by
      rw [pow_two]; change times _ _ = _; simp [times, show twist .a .a = (1,0,0) from rfl, turn, compose, transP]
    rw [eq] at h2
    have := shiftRegular _ _ _ hn h2
    omega
  | b =>
    have eq : P.mk (x,y,z) .b ^ 2 = transP 0 (y+y+1) 0 := by
      rw [pow_two]; change times _ _ = _; simp [times, show twist .b .b = (0,1,0) from rfl, turn, compose, transP]
    rw [eq] at h2
    have := shiftRegular _ _ _ hn h2
    omega
  | c =>
    have eq : P.mk (x,y,z) .c ^ 2 = transP 0 0 (z+z+1) := by
      rw [pow_two]; change times _ _ = _; simp [times, show twist .c .c = (0,0,1) from rfl, turn, compose, transP]
    rw [eq] at h2
    have := shiftRegular _ _ _ hn h2
    omega

theorem noSection (f : Sheet →* P) (h : ∀ i, proj (f i) = i) : False := by
  have eq := KzdPromislow.torsionFree (f .a) 2 (by decide) (by
    rw [← map_pow, show Sheet.a ^ 2 = 1 by decide, map_one])
  have he := h .a
  rw [eq, map_one] at he
  exact (by decide : (1 : Sheet) ≠ .a) he

end KaplanskyCharZeroAndTorsionFreeGroupRings
