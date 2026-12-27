module
public import ZeroSumSliceRank.BipartiteTerms

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable (K : Type*) [Field K]

def paired (x : Fin 4 → Bool) : K :=
  (if x 0 = x 1 then 1 else 0) * (if x 2 = x 3 then 1 else 0)

theorem one_partition : Piece univ (paired K) := by
  refine ⟨{0,1}, {2,3}, by decide, by decide, by decide, by decide,
    fun x => if x 0 = x 1 then 1 else 0, fun x => if x 2 = x 3 then 1 else 0, ?_, ?_, fun _ => rfl⟩
  · intro x y e
    simp only [e 0 (by decide), e 1 (by decide)]
  intro x y e
  simp only [e 2 (by decide), e 3 (by decide)]

theorem not_one_slice (i : Fin 4) : ¬ Slice i (paired K) := by
  rintro ⟨g,h,hh,he⟩
  have e (b : Bool) : g b * h (fun _ => b) = 1 := by
    simpa [paired] using (he (fun _ => b)).symm
  have z : paired K (Function.update (fun _ => false) i true) = 0 := by
    fin_cases i <;> norm_num [paired, Function.update]
  rw [he, hh, Function.update_self] at z
  rcases mul_eq_zero.mp z with a | a
  · have := e true
    simp [a] at this
  have := e false
  simp [a] at this

theorem two_slices : ∃ f : Bool → (Fin 4 → Bool) → K, (∀ b, Slice 0 (f b)) ∧
    ∀ x, (∑ b, f b x) = paired K x := by
  refine ⟨fun b x => (if x 0 = b then 1 else 0) *
    ((if b = x 1 then 1 else 0) * (if x 2 = x 3 then 1 else 0)), ?_, ?_⟩
  · intro b
    exact ⟨fun z => if z = b then 1 else 0,
      fun x => (if b = x 1 then 1 else 0) * (if x 2 = x 3 then 1 else 0),
      by intros; simp [Function.update], fun _ => rfl⟩
  intro x
  rw [Fintype.sum_bool]
  cases h : x 0 <;> simp [paired, h]

theorem torsion_loss :
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0 ∧
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by
  rw [map_ofNat]
  decide

end ZeroSumSliceRank
