import RotaLorentzianAndAbsorption.RlaFractional

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {E K : Type} [DecidableEq K]

def colours (f : E → K) : RankMat E where
  r X := (X.image f).card
  bound _ := Finset.card_image_le
  mono h := Finset.card_le_card (Finset.image_mono _ h)
  submod X Y _ := by
    rw [Finset.image_union]
    have h := Finset.card_le_card (show (X ∩ Y).image f ⊆ X.image f ∩ Y.image f from
      Finset.subset_inter (Finset.image_mono _ Finset.inter_subset_left)
        (Finset.image_mono _ Finset.inter_subset_right))
    have := Finset.card_union_add_card_inter (X.image f) (Y.image f)
    omega

abbrev Four := Bool × Bool

def parallelTwo : RankMat Four := colours Prod.snd

def diagTwo : Finset Four := {(false,false),(true,true)}

def antiTwo : Finset Four := {(false,true),(true,false)}

def pairFamily : Finset (Finset Four) := {diagTwo,antiTwo}

theorem validTwo : Square parallelTwo := by
  unfold Square
  decide +kernel

theorem twoCommon (T : Finset Four) : Common parallelTwo Prod.fst T ↔ T ∈ pairFamily := by
  suffices h : ∀ S : Finset Four, Common parallelTwo Prod.fst S ↔ S ∈ pairFamily from h T
  unfold Common
  decide +kernel

def swappable [DecidableEq E] (F : Finset (Finset E)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ e ∈ A \ B, ∃ f ∈ B \ A, insert f (A.erase e) ∈ F

theorem supportWall : ¬ swappable pairFamily := by
  intro h
  have hx := h diagTwo (by decide +kernel) antiTwo (by decide +kernel)
    (false,false) (by decide +kernel)
  exact (by decide +kernel : ¬ ∃ f ∈ antiTwo \ diagTwo,
    insert f (diagTwo.erase (false,false)) ∈ pairFamily) hx

def pairPoly (x : Four → ℚ) : ℚ := ∑ T ∈ pairFamily, ∏ e ∈ T, x e

theorem pairExpansion (x : Four → ℚ) :
    pairPoly x = x (false,false)*x (true,true) + x (false,true)*x (true,false) := by
  rw [pairPoly, pairFamily, Finset.sum_insert (by decide +kernel : diagTwo ∉ ({antiTwo} : Finset (Finset Four)))]
  simp [diagTwo,antiTwo]

-- Polarization identifies the Hessian without any approximation.
def pairHessian (u v : Four → ℚ) : ℚ :=
  pairPoly (u + v) - pairPoly u - pairPoly v

def eigPair (s : ℚ) (a b : ℚ) (i : Four) : ℚ :=
  if i.1 then s * (if i.2 then a else b) else if i.2 then b else a

theorem hessianDiagonal (a b c d : ℚ) :
    pairHessian (eigPair 1 a b + eigPair (-1) c d)
      (eigPair 1 a b + eigPair (-1) c d) =
      2 * (a^2 + b^2 - c^2 - d^2) := by
  simp [pairHessian,pairExpansion,eigPair]
  ring

theorem hessianCoordinates (x : Four → ℚ) :
    ∃ a b c d, x = eigPair 1 a b + eigPair (-1) c d := by
  refine ⟨(x (false,false)+x (true,true))/2,(x (false,true)+x (true,false))/2,
    (x (false,false)-x (true,true))/2,(x (false,true)-x (true,false))/2,?_⟩
  funext i
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> simp [eigPair] <;> ring

theorem positivePlane (a b : ℚ) (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < pairHessian (eigPair 1 a b) (eigPair 1 a b) := by
  have h : 0 < a^2 + b^2 := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg b)
    exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero h)
  have he := hessianDiagonal a b 0 0
  have hz : eigPair (-1) 0 0 = 0 := by funext i; simp [eigPair]
  rw [hz, add_zero] at he
  rw [he]
  linarith only [h]

theorem squareSupport :
    ((pairFamily ×ˢ pairFamily).filter (fun p => Disjoint p.1 p.2 ∧
      p.1 ∪ p.2 = Finset.univ)).card = 2 := by decide +kernel

end RotaLorentzianAndAbsorption
