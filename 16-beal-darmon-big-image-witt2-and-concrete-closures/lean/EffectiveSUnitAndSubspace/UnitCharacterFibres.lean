import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.UnitCharacterFibres

/-! Character fibres of a translate contained in an affine sum hyperplane. -/

variable {T F I : Type*} [Monoid T] [Field F] [Fintype I]

def NoSubsum (a : I → F) : Prop :=
  ∀ J : Finset I, J.Nonempty → J ≠ Finset.univ → ∑ i ∈ J, a i ≠ 0

def LiesOnSum (a : I → F) (χ : I → T →* F) : Prop :=
  ∀ t : T, ∑ i, a i * χ i t = 1

theorem collect [DecidableEq (T →* F)] (a : I → F) (χ : I → T →* F)
    (s : Finset (T →* F)) (hs : ∀ i, χ i ∈ s) :
    (∑ c ∈ s, (∑ i with χ i = c, a i) • (c : T → F)) =
      ∑ i, a i • (χ i : T → F) := by
  calc
    _ = ∑ c ∈ s, ∑ i with χ i = c, a i • (χ i : T → F) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i _ => hs i) _

theorem block_sum [DecidableEq (T →* F)] {a : I → F} {χ : I → T →* F}
    (h : LiesOnSum a χ) (c : T →* F) :
    (∑ i with χ i = c, a i) = if c = 1 then 1 else 0 := by
  let s := insert c (insert 1 (Finset.univ.image χ))
  have hc : c ∈ s := by simp [s]
  have h1 : (1 : T →* F) ∈ s := by simp [s]
  have hs : ∀ i, χ i ∈ s := fun i => by simp [s]
  let f := fun b : T →* F => ∑ i with χ i = b, a i
  let g := fun b : T →* F => if b = 1 then (1 : F) else 0
  have eq : (∑ b ∈ s, f b • (b : T → F)) = ∑ b ∈ s, g b • (b : T → F) := by
    dsimp only [f, g]
    rw [collect a χ s hs]
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h t, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_ite_eq' s 1 (fun b : T →* F => b t)]
    simp [h1]
  exact (linearIndependent_iff'ₛ.mp (linearIndependent_monoidHom T F)) s f g eq c hc

theorem trivial_occurs {a : I → F} {χ : I → T →* F} (h : LiesOnSum a χ) :
    ∃ i, χ i = 1 := by
  classical
  by_contra! hnone
  have he : Finset.univ.filter (fun i => χ i = 1) = ∅ := by
    ext i
    simp [hnone i]
  have hb := block_sum h 1
  simp [he] at hb

theorem forced_vanishing {a : I → F} {χ : I → T →* F}
    (h : LiesOnSum a χ) (moves : ∃ i, χ i ≠ 1) :
    ∃ J : Finset I, J.Nonempty ∧ J ≠ Finset.univ ∧ ∑ i ∈ J, a i = 0 := by
  classical
  obtain ⟨i, hi⟩ := moves
  obtain ⟨j, hj⟩ := trivial_occurs h
  refine ⟨Finset.univ.filter (fun k => χ k = χ i), ⟨i, by simp⟩, ?_, ?_⟩
  · intro he
    have hm := he.symm ▸ (Finset.mem_univ j)
    exact hi (((Finset.mem_filter.mp hm).2).symm.trans hj)
  · simpa [hi] using block_sum h (χ i)

theorem fixed_characters {a : I → F} {χ : I → T →* F}
    (h : LiesOnSum a χ) (clean : NoSubsum a) (i : I) : χ i = 1 := by
  by_contra hn
  obtain ⟨J, hJ, proper, hz⟩ := forced_vanishing h ⟨i, hn⟩
  exact clean J hJ proper hz

end EffectiveSUnitAndSubspace.UnitCharacterFibres

#print axioms EffectiveSUnitAndSubspace.UnitCharacterFibres.collect
#print axioms EffectiveSUnitAndSubspace.UnitCharacterFibres.block_sum
#print axioms EffectiveSUnitAndSubspace.UnitCharacterFibres.trivial_occurs
#print axioms EffectiveSUnitAndSubspace.UnitCharacterFibres.forced_vanishing
#print axioms EffectiveSUnitAndSubspace.UnitCharacterFibres.fixed_characters
