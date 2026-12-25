import TwistCompatibility.Genus2.Local.Triples

noncomputable section
namespace TwistCompatibility.Genus2.Local.Edge
open Family Module
local notation "𝔹" => ZMod 2

/-- For roots 0,a,b these are the unit signs of the coefficient,
a, b and a-b. The last pair has depth n. -/
structure Cubic where
  d : 𝔹
  α : 𝔹
  β : 𝔹
  γ : 𝔹
  n : ℕ
  outside : n ≠ 0 → α = β

namespace Cubic
variable (E : Cubic)

def S (ε : 𝔹) : Module.End 𝔹 Pair where
  toFun x := ![(E.d+E.α)*x 0+(E.α+E.β)*x 1,(E.α+E.γ)*x 0+(E.d+E.α+ε)*x 1]
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

def R : Module.End 𝔹 Pair where
  toFun x := ![x 0,x 1+E.n*x 0]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]; abel
  map_smul' := by intros; ext i; fin_cases i <;> simp [mul_left_comm,mul_add]

def block (ε : 𝔹) : Block :=
  ⟨E.n != 0,E.n,E.d+E.α == 1,(E.S ε).comp E.R⟩

theorem root_columns (ε : 𝔹) :
    E.S ε ![0,1] = ![E.α+E.β,E.d+E.α+ε] ∧
    E.S ε ![1,0] = ![E.d+E.α,E.α+E.γ] ∧
    E.R ![0,1] = ![0,1] ∧ E.R ![1,0] = ![1,(E.n : 𝔹)] := by
  simp [S,R]

theorem delta (ε : 𝔹) : (E.block ε).delta = E.R := by
  have hn : (E.block ε).n = E.n := by
    by_cases h : E.n = 0 <;> simp [Block.n,block,h]
  ext v i
  fin_cases i <;> simp [Block.delta,R,hn]

def unit (ε : 𝔹) (z : Bool) (x : Pair) := E.S ε x + if z then x else 0

theorem ramified (ε : 𝔹) (z : Bool) (v u : Pair) :
    (v,u) ∈ (E.block ε).L true z ↔ ∃ x, v = E.R x ∧ u = E.unit ε z x := by
  rw [graph_mem,delta]
  have hi : Function.Involutive E.R := E.delta ε ▸ delta_sq (E.block ε)
  constructor
  · intro h
    exact ⟨E.R v,(hi v).symm,h⟩
  · rintro ⟨x,rfl,rfl⟩
    change E.unit ε z x = E.S ε (E.R (E.R x)) + if z then E.R (E.R x) else 0
    rw [hi]; rfl

theorem self_pair (ε : 𝔹) (x y : Pair) :
    planeForm (E.R x) (E.S ε y) + planeForm (E.S ε x) (E.R y) +
      ε * planeForm (E.R x) (E.R y) = 0 := by
  by_cases h : E.n = 0
  · simp [planeForm,R,S,h]
    grind
  · simp [planeForm,R,S,E.outside h,CharTwo.add_self_eq_zero]
    grind

theorem isotropic (ε : 𝔹) (t z : Bool) (x : Site) (hx : x ∈ (E.block ε).L t z)
    (y : Site) (hy : y ∈ (E.block ε).L t z) : planeOdd ε x y = 0 := by
  rcases x with ⟨v,u⟩
  rcases y with ⟨w,q⟩
  cases t
  · rw [unit_mem] at hx hy
    split at hx
    · rename_i hp
      rw [ite_eq_left hp] at hy
      unfold planeOdd planeForm
      dsimp only
      rw [hx.1,hy.1]
      split at hx <;> split at hy <;> grind
    · rename_i hp
      rw [ite_eq_right hp] at hy
      simp [planeOdd,planeForm,hx,hy]
  · obtain ⟨x,rfl,rfl⟩ := (E.ramified ε z v u).mp hx
    obtain ⟨y,rfl,rfl⟩ := (E.ramified ε z w q).mp hy
    cases z
    · simpa [planeOdd,unit] using E.self_pair ε x y
    have he := E.self_pair ε x y
    simp [planeOdd,unit,planeForm,R] at he ⊢
    grind

end Cubic

theorem lagrangian (A B : Cubic) (ε : 𝔹) (t : Bool) (l : ℕ) (z : Bool) :
    let U := conditions (A.block ε) (B.block ε) t l z
    (Star.oddForm ε).orthogonal U = U := by
  apply Star.lagrangian ε (dimension_four _ _ _ _ _)
  intro x hx y hy
  rw [conditions,together_iff] at hx hy
  rw [odd_split,A.isotropic _ _ _ _ hx.1 _ hy.1,B.isotropic _ _ _ _ hx.2 _ hy.2,zero_add]

end TwistCompatibility.Genus2.Local.Edge
