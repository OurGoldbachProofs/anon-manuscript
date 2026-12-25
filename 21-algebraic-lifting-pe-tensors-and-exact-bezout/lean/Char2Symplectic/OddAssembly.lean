import Char2Symplectic.OddGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 512

noncomputable section
namespace Char2Symplectic.Critical
open Matrix PosOneInThreeSat

variable {F K I : Type} [Field F] [Field K] {m c : ℕ}

def IsAffine (f : (Port c → K) → K) : Prop :=
  ∀ x, f 0 + ∑ v, x v * (f (Pi.single v 1) - f 0) = f x

theorem IsAffine.constant (a : K) : IsAffine (c := c) (fun _ => a) := by
  intro x
  simp

theorem IsAffine.proj (v : Port c) : IsAffine (K := K) (fun x => x v) := by
  intro x
  simp [Pi.single_apply]

theorem IsAffine.minus {f g : (Port c → K) → K} (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine (fun x => f x - g x) := by
  intro x
  have e v : x v * (f (Pi.single v 1) - g (Pi.single v 1) - (f 0 - g 0)) =
      x v * (f (Pi.single v 1) - f 0) - x v * (g (Pi.single v 1) - g 0) := by ring
  simp only [e, Finset.sum_sub_distrib]
  rw [← hf x,← hg x]
  ring

theorem IsAffine.negated {f : (Port c → K) → K} (hf : IsAffine f) :
    IsAffine (fun x => -f x) := by
  simpa using (IsAffine.constant 0).minus hf

theorem IsAffine.plus {f g : (Port c → K) → K} (hf : IsAffine f) (hg : IsAffine g) :
    IsAffine (fun x => f x + g x) := by
  simpa using hf.minus hg.negated

theorem gatesAff (w t : K) (a b : Twelve × V c) :
    IsAffine fun x => gates w t x a b := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  by_cases h : i = j
  · subst j
    simp only [gates,blockDiagonal_apply_eq]
    rcases a with a|a <;> rcases b with b|b <;> try exact IsAffine.constant _
    by_cases e : a = b
    · subst b
      simp only [gate,fromBlocks_apply₁₁,update,diagonal_apply_eq]
      unfold Six at a
      fin_cases a <;> simp <;> first | exact IsAffine.proj _ | exact (IsAffine.proj _).negated
    · simp only [gate,fromBlocks_apply₁₁,update,diagonal_apply_ne _ e]
      exact IsAffine.constant _
  · simp only [gates,blockDiagonal_apply_ne _ _ _ h]
    exact IsAffine.constant _

theorem testsAff (a b : Fin 4 × Fin c) :
    IsAffine (K := K) fun x => tests x a b := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  by_cases h : i = j
  · subst j
    simp only [tests,blockDiagonal_apply_eq]
    fin_cases a <;> fin_cases b <;> simp [clause] <;>
      first | exact IsAffine.constant _ | exact (IsAffine.constant _).minus (IsAffine.proj _)
  · simp only [tests,blockDiagonal_apply_ne _ _ _ h]
    exact IsAffine.constant _

def Star (σ : K →+* K) (M : Matrix I I K) : Prop := ∀ i j, σ (M j i) = M i j

variable [DecidableEq F] (φ : Formula m c) (ι : F →+* K) (w : F) (t : K)

def direction (v : Port c) : Matrix (Rows w c) (Rows w c) K :=
  pencil φ ι w t (Pi.single v 1) - pencil φ ι w t 0

set_option maxHeartbeats 700000 in
theorem pencilAff (a b : Rows w c) : IsAffine fun x => pencil φ ι w t x a b := by
  rcases a with a|a|a|a <;> rcases b with b|b|b|b <;>
    simp only [pencil,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.zero_apply] <;> try exact IsAffine.constant 0
  · by_cases h : a = b
    · subst b
      simp only [bans,diagonal_apply_eq]
      exact (IsAffine.proj _).minus (IsAffine.constant _)
    · simp only [bans,diagonal_apply_ne _ h]
      exact IsAffine.constant _
  · exact gatesAff _ _ _ _
  · by_cases h : a = b
    · subst b
      simp only [wires,diagonal_apply_eq]
      exact ((IsAffine.proj _).plus (IsAffine.proj _)).minus (IsAffine.constant _)
    · simp only [wires,diagonal_apply_ne _ h]
      exact IsAffine.constant _
  · exact testsAff _ _

theorem pencilExpand (x : Port c → K) :
    pencil φ ι w t 0 + ∑ v, x v • direction φ ι w t v = pencil φ ι w t x := by
  ext i j
  simpa only [direction, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul] using pencilAff φ ι w t i j x

variable (σ : K →+* K) (hf : ∀ a : F, σ (ι a) = ι a) (ht : σ t = 1-t)
include hf ht

theorem pencilStar (x : Port c → K) (hx : ∀ v, σ (x v) = x v) :
    Star σ (pencil φ ι w t x) := by
  rintro (a|⟨a,i⟩|a|⟨a,i⟩) (b|⟨b,j⟩|b|⟨b,j⟩) <;>
    simp only [pencil,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply,map_zero]
  · by_cases e : a = b <;> simp [bans,e,Ne.symm,hf,hx]
  · by_cases e : i = j
    · subst j
      simp only [gates,blockDiagonal_apply_eq]
      exact gateStar _ _ _ _ _ σ (by simp [hf]) ht (hx _) (hx _) (hx _) _ _
    · simp [gates,blockDiagonal_apply_ne _ _ _ e,blockDiagonal_apply_ne _ _ _ (Ne.symm e)]
  · by_cases e : a = b <;> simp [wires,e,Ne.symm,hx]
  · by_cases e : i = j
    · subst j
      simp only [tests,blockDiagonal_apply_eq]
      fin_cases a <;> fin_cases b <;> simp [clause,hx]
      rw [show (3 : K) = 1+1+1 by ring, map_add, map_add, map_one]
    · simp [tests,blockDiagonal_apply_ne _ _ _ e,blockDiagonal_apply_ne _ _ _ (Ne.symm e)]

theorem directionStar (v : Port c) : Star σ (direction φ ι w t v) := by
  have h := pencilStar φ ι w t σ hf ht
  intro i j
  rw [direction,Matrix.sub_apply,Matrix.sub_apply,map_sub,
    h _ (by intro u; simp [Pi.single_apply]) i j,h _ (by simp) i j]

end Char2Symplectic.Critical
