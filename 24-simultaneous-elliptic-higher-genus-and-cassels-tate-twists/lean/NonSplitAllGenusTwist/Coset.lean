import NonSplitAllGenusTwist.OneSurplus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Block
open Finset
variable {I P V : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module F V]

theorem translate (L : (P → F) →ₗ[F] V) (b : V) (x y : P → F) (h : L x = b) :
    L y = b ↔ y-x ∈ LinearMap.ker L := by
  rw [LinearMap.mem_ker,map_sub,h,sub_eq_zero]

variable [DecidableEq P]
def bits (S : Finset P) : P → F := fun p => if p ∈ S then 1 else 0

theorem all_bits [Fintype P] (a : P → F) : ∃ S, bits S = a := by
  refine ⟨univ.filter (fun p => a p = 1),?_⟩
  ext p
  rcases (by decide : ∀ z : F, z = 0 ∨ z = 1) (a p) with h | h <;> simp [bits,h]

variable [DecidableEq V]
def restricted (L : (P → F) →ₗ[F] V) (b : V) (test : Finset P → F) (T : Finset P) : F :=
  ∑ S ∈ T.powerset, if L (bits S) = b then test S else 0

theorem detect_coset (L : (P → F) →ₗ[F] V) (b : V) (test : Finset P → F) :
    (∃ T, restricted L b test T ≠ 0) ↔ ∃ S, L (bits S) = b ∧ test S ≠ 0 := by
  unfold restricted
  rw [detect (fun S => if L (bits S) = b then test S else 0)]
  simp

def certified (L : (P → F) →ₗ[F] V) (b : V)
    (M : Finset P → Matrix I I F) (r : ℕ) : Prop :=
  (r = 0 ∧ ∃ T, restricted L b (fun S => (M S).det) T ≠ 0) ∨
  (r = 1 ∧ ∃ j u T, restricted L b (fun S => oneBit (M S) j u) T ≠ 0)

theorem exact_coset (L : (P → F) →ₗ[F] V) (b : V) (M : Finset P → Matrix I I F)
    (r : ℕ) (hr : r ≤ 1) :
    certified L b M r ↔ ∃ S, L (bits S) = b ∧ nullity (M S) = r := by
  unfold certified
  simp_rw [detect_coset]
  interval_cases r
  · simp [nullity_zero]
  simp only [one_ne_zero,false_and,false_or,true_and,one_test]
  grind

theorem obstruction (L : (P → F) →ₗ[F] V) (b : V)
    (M : Finset P → Matrix I I F) :
    (¬ certified L b M 0 ∧ ¬ certified L b M 1) ↔
      ∀ S, L (bits S) = b → 2 ≤ nullity (M S) := by
  rw [exact_coset L b M 0 (by decide),exact_coset L b M 1 le_rfl]
  grind

theorem shared (L : (P → F) →ₗ[F] V) (b : V)
    (p : I → P) (A D : Matrix I I F) (T : Finset P) :
    restricted L b (fun S => (atLabel p A D S).det) T =
      ∑ S ∈ T.powerset, if L (bits S) = b then ∑ U ∈ S.powerset, coeff p A D U else 0 := by
  simp only [restricted,expansion]
end NonSplitAllGenusTwist.Block
