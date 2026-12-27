import LogRankSignedRectangleAndTensorSystems.LrsSBoxes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- Coordinate zero is the first axis; depth k has k+1 axes.
abbrev Axes (D : ℕ → Type) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) (D 0) (fun k T => T × D (k+1))

noncomputable abbrev axisFinite (D : ℕ → Type) [∀ i, Fintype (D i)] :
    (k : ℕ) → Fintype (Axes D k) :=
  Nat.rec (motive := fun k => Fintype (Axes D k))
    (inferInstanceAs (Fintype (D 0)))
    (fun k prev => by
      let := prev
      exact inferInstanceAs (Fintype (Axes D k × D (k+1))))

def axisBox (D : ℕ → Type) : (k : ℕ) → Set (Axes D k) → Prop :=
  Nat.rec (motive := fun k => Set (Axes D k) → Prop)
    (fun _ => True) (fun k prev => appendBox prev (D (k+1)))

def pureArray (D : ℕ → Type) : (k : ℕ) → (Axes D k → ℝ) → Prop :=
  Nat.rec (motive := fun k => (Axes D k → ℝ) → Prop)
    (fun _ => True) (fun k prev f => ∃ g : Axes D k → ℝ, ∃ v : D (k+1) → ℝ,
      prev g ∧ ∀ x y, f (x,y) = g x * v y)

def rankExpansion (D : ℕ → Type) (k : ℕ) (f : Axes D k → ℝ) (r : ℕ) : Prop :=
  ∃ g : Fin r → Axes D k → ℝ, (∀ i, pureArray D k (g i)) ∧ ∀ x, f x = ∑ i, g i x

variable {D : ℕ → Type} {k r : ℕ}

theorem pure_scale {f : Axes D k → ℝ} (h : pureArray D k f) (c : ℝ) :
    pureArray D k (fun x => c * f x) := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    obtain ⟨g,v,hg,e⟩ := h
    refine ⟨g,fun y => c * v y,hg,fun x y => ?_⟩
    simp only [e]
    ring

theorem expansion_layers {f : Axes D (k+1) → ℝ} (h : rankExpansion D (k+1) f r) :
    (∃ A : Matrix (Axes D k) (Fin r) ℝ, ∃ B : Matrix (Fin r) (D (k+1)) ℝ,
      ∀ x y, f (x,y) = (A * B) x y) ∧
    ∀ y : D (k+1), rankExpansion D k (fun x => f (x,y)) r := by
  obtain ⟨g,hg,e⟩ := h
  have decomp (i : Fin r) : ∃ a : Axes D k → ℝ, ∃ b : D (k+1) → ℝ,
      pureArray D k a ∧ ∀ x y, g i (x,y) = a x * b y := hg i
  choose a b ha he using decomp
  constructor
  · refine ⟨Matrix.of fun x i => a i x, Matrix.of b, fun x y => ?_⟩
    exact (e (x,y)).trans (Fintype.sum_congr _ _ (fun i => he i x y))
  · intro y
    exact ⟨fun i x => b i y * a i x,fun i => pure_scale (ha i) (b i y),fun x =>
      (e (x,y)).trans (Fintype.sum_congr _ _ (fun i => (he i x y).trans (mul_comm _ _)))⟩

-- A rank-r expansion gives at most (4r(ceil(log₂ r)+1))^k signed boxes.
-- Dimensions may be different, and any of the coordinate types may be empty.
theorem hls_tensor [∀ i, Fintype (D i)] {f : Axes D k → ℝ}
    (hb : ∀ x, f x = 0 ∨ f x = 1) (h : rankExpansion D k f r) :
    BoxSum (axisBox D k) f (hlsCost r ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨1,le_rfl,fun _ => {i | f i = 1},fun _ => 1,fun _ => True.intro,
      fun _ => Or.inl rfl,fun x => ?_⟩
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    rcases hb x with e|e
    · rw [bit_of_notMem (show x ∉ {i | f i = 1} from (show f x ≠ 1 from e ▸ zero_ne_one)), e]
    · exact e.trans (bit_of_mem (show x ∈ {i | f i = 1} from e)).symm
  | succ k ih =>
    let := axisFinite D k
    let M : Matrix (Axes D k) (D (k+1)) ℝ := Matrix.of fun x y => f (x,y)
    obtain ⟨⟨A,B,e⟩,hs⟩ := expansion_layers h
    have eq : M = A * B := Matrix.ext e
    have hr : M.rank ≤ r := by
      rw [eq]
      exact (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans_eq
        (Fintype.card_fin _))
    rw [pow_succ']
    exact box_slice_lift (P := axisBox D k) (fun x y => hb (x,y)) hr
      (fun y => ih (fun x => hb (x,y)) (hs y))

end LogRankSignedRectangleAndTensorSystems
