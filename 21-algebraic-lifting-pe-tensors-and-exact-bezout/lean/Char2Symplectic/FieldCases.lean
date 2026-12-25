import Char2Symplectic.OddReduction
import Char2Symplectic.Determinants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 512

noncomputable section
namespace Char2Symplectic.Critical
open Matrix PosOneInThreeSat Polynomial

variable {F K : Type} [Field F] [Field K]

theorem traceOne (σ : K →+* K) (hi : Function.Involutive σ) (hn : ∃ a, σ a ≠ a) :
    ∃ t, σ t = 1-t := by
  obtain ⟨a,ha⟩ := hn
  refine ⟨a / (a - σ a),?_⟩
  rw [map_div₀,map_sub,hi]
  have h : a - σ a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have g : σ a - a ≠ 0 := sub_ne_zero.mpr ha
  field_simp
  ring

variable [Fintype F]

theorem thirdValue (hq : 3 ≤ Fintype.card F) : ∃ w : F, w ≠ 0 ∧ w ≠ 1 := by
  classical
  by_contra! h
  have sub : (Finset.univ : Finset F) ⊆ {0,1} := by
    intro i _
    by_cases hi : i = 0
    · simp [hi]
    simp [h i hi]
  have he := Finset.card_le_card sub
  simp only [Finset.card_univ,Finset.card_insert_of_notMem (by simp : (0:F) ∉ ({1} : Finset F)),
    Finset.card_singleton] at he
  omega

/-- Even an arbitrary existential choice of other parameters cannot save
rank at a coordinate whose only feasible value is a prescribed color. -/
theorem isolatedValue {I T : Type} [Fintype I] [DecidableEq I]
    (ι : F →+* K) (A : T → Matrix I I K) (B : Matrix I I K) (a : F)
    (ha : ∃ t, (A t + ι a • B).det ≠ 0)
    (only : ∀ x, (∃ t, (A t + ι x • B).det ≠ 0) → x = a) :
    Fintype.card F - 1 ≤ B.rank := by
  classical
  obtain ⟨t,ht⟩ := ha
  by_contra! h
  let g := fun x : {x : F // x ≠ a} => ι x
  have hin : Function.Injective g := ι.injective.comp Subtype.val_injective
  have hz : (line (A t) B).det = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hin
    · intro x
      change evalRingHom (ι x) _ = _
      rw [RingHom.map_det,evalLine]
      exact by_contra fun hn => x.property (only _ ⟨t,hn⟩)
    · apply lt_of_le_of_lt (lineDegree (A t) B)
      simpa using h
  apply ht
  have he := congrArg (evalRingHom (ι a)) hz
  rwa [RingHom.map_det,evalLine,map_zero] at he

variable [DecidableEq F] {m c : ℕ}

theorem hermitianCase (φ : Formula m c) (ι : F →+* K) (σ : K →+* K)
    (hf : ∀ a, σ (ι a) = ι a) (hi : Function.Involutive σ) (hn : ∃ a, σ a ≠ a)
    (hq : 3 ≤ Fintype.card F) :
    ∃ (w : F) (A : Matrix (Rows w c) (Rows w c) K) (B : Port c → Matrix (Rows w c) (Rows w c) K),
      Star σ A ∧ (∀ v, Star σ (B v) ∧ (B v).rank ≤ Fintype.card F) ∧
      ((∃ x : Port c → F, (A + ∑ v, ι (x v) • B v).det ≠ 0) ↔ Satisfiable φ) := by
  obtain ⟨w,hw,hw'⟩ := thirdValue (F := F) hq
  obtain ⟨t,ht⟩ := traceOne σ hi hn
  exact ⟨w,_,_,reduction φ ι σ hf hw hw' ht⟩

theorem oddCase (φ : Formula m c) (h₂ : (2 : F) ≠ 0) (hq : 3 ≤ Fintype.card F) :
    ∃ (w : F) (A : Matrix (Rows w c) (Rows w c) F) (B : Port c → Matrix (Rows w c) (Rows w c) F),
      Aᵀ = A ∧ (∀ v, (B v)ᵀ = B v ∧ (B v).rank ≤ Fintype.card F) ∧
      ((∃ x : Port c → F, (A + ∑ v, x v • B v).det ≠ 0) ↔ Satisfiable φ) := by
  obtain ⟨w,hw,hw'⟩ := thirdValue (F := F) hq
  have ht : RingHom.id F (2 : F)⁻¹ = 1 - (2 : F)⁻¹ := by
    change (2 : F)⁻¹ = _
    field_simp
    ring
  obtain ⟨ha,hb,hp⟩ := reduction φ (RingHom.id F) (RingHom.id F) (fun _ => rfl) hw hw' ht
  exact ⟨w,pencil φ (RingHom.id F) w _ 0,direction φ (RingHom.id F) w _,
    Matrix.ext ha,fun v => ⟨Matrix.ext (hb v).1,(hb v).2⟩,hp⟩

end Char2Symplectic.Critical
