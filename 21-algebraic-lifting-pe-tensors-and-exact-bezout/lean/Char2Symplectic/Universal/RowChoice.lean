import Char2Symplectic.Universal.PointCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Frequency.Pencil
open Matrix Submodule
variable {K : Type} [Field K] {n m : ℕ} (A : Pencil K n m)

/-- The chosen rows, together with the all-ones row, are independent. -/
def Selected (p : (Fin n → K) × (Fin m → K)) (I : Finset (Fin m)) : Prop :=
  LinearIndependent K ((A.C p.1 p.2).submatrix (Option.map (fun i : ↥I => i.val)) id).row

theorem selectRows {d r : ℕ} {p : (Fin n → K) × (Fin m → K)}
    (hn : 0 < n) (hp : A.inStratum d r p) :
    ∃ I : Finset (Fin m), I.card = d ∧ A.Selected p I := by
  classical
  let c := (A.C p.1 p.2).row
  have h0 : LinearIndepOn K c {none} := by
    apply (linearIndepOn_singleton_iff K).mpr
    intro h
    exact one_ne_zero (congrFun h ⟨0, hn⟩ : (1 : K) = 0)
  obtain ⟨s, _, hs, hsp, hli⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  let I := Finset.univ.filter (fun i : Fin m => some i ∈ s)
  have hI (i : Fin m) : i ∈ I ↔ some i ∈ s := by simp [I]
  let j : Option ↥I → Option (Fin m) := Option.map Subtype.val
  have hjs (i : Option ↥I) : j i ∈ s := by
    cases i with
    | none => exact hs (Set.mem_singleton _)
    | some a => exact (hI _).mp a.property
  let f : Option ↥I → s := fun i => ⟨j i, hjs i⟩
  have hind : LinearIndependent K (c ∘ j) :=
    hli.linearIndependent_restrict.comp f (fun _ _ h =>
      Option.map_injective Subtype.val_injective (congrArg Subtype.val h))
  refine ⟨I, ?_, hind⟩
  have he : Set.range (c ∘ j) = c '' s := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨j i, hjs i, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | none => exact ⟨none, rfl⟩
      | some a => exact ⟨some ⟨a, (hI _).mpr hi⟩, rfl⟩
  have hspan : span K (Set.range c) = span K (Set.range (c ∘ j)) := by
    rw [he]
    apply le_antisymm
    · apply span_le.mpr
      rwa [Set.image_univ] at hsp
    · exact span_mono (Set.image_subset_range c s)
  have hr : (A.C p.1 p.2).rank = d + 1 := hp.1
  rw [rank_eq_finrank_span_row, hspan, finrank_span_eq_card hind, Fintype.card_option,
    Fintype.card_coe] at hr
  exact Nat.succ.inj hr

variable {d r : ℕ} {p q : (Fin n → K) × (Fin m → K)} {I : Finset (Fin m)}

/-- A consistent right side on every row is determined by its values on a row basis. -/
theorem Selected.extend_eq (hp : A.inStratum d r p) (hi : I.card = d) (hs : A.Selected p I)
    {x y : Fin n → K} (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (h : ∀ i : ↥I, (A.D p.1 p.2 *ᵥ x) i = (A.D p.1 p.2 *ᵥ y) i) :
    A.D p.1 p.2 *ᵥ x = A.D p.1 p.2 *ᵥ y := by
  let c := (A.C p.1 p.2).row
  let j : Option ↥I → Option (Fin m) := Option.map Subtype.val
  change LinearIndependent K (c ∘ j) at hs
  have he : span K (Set.range (c ∘ j)) = span K (Set.range c) := by
    apply Submodule.eq_of_le_of_finrank_eq (span_mono (Set.range_comp_subset_range j c))
    have hr : (A.C p.1 p.2).rank = d + 1 := hp.1
    rw [finrank_span_eq_card hs, Fintype.card_option, Fintype.card_coe, hi,
      ← hr, rank_eq_finrank_span_row]
  funext l
  suffices ∀ v ∈ span K (Set.range (c ∘ j)), v ⬝ᵥ x = v ⬝ᵥ y by
    apply this (c (some l))
    rw [he]
    exact subset_span (Set.mem_range_self (some l))
  intro v hm
  induction hm using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨i, rfl⟩
    cases i with
    | none =>
      change (fun _ => (1 : K)) ⬝ᵥ x = (fun _ => (1 : K)) ⬝ᵥ y
      simp [dotProduct, hx, hy]
    | some a => exact h a
  | zero => simp
  | add a b _ _ ha hb => rw [add_dotProduct, add_dotProduct, ha, hb]
  | smul t a _ ha => rw [smul_dotProduct, smul_dotProduct, ha]

theorem D_component {t : Fin n → K} {g h : Fin m → K} {x : Fin n → K} {j : Fin m}
    (he : A.D t g *ᵥ x = A.D t h *ᵥ x) (hx : (A.B *ᵥ x) j ≠ 0) : g j = h j := by
  have hj := congrFun he j
  simp only [D, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
    Matrix.mulVec_diagonal, add_right_inj] at hj
  exact mul_right_cancel₀ hx hj

/-- Once the frequency and the selected coefficients are fixed, common feasibility and
the row-wise nonvanishing condition force all the other coefficients as well. -/
theorem selected_unique [CharP K 2] (hp : A.inStratum d r p) (hq : A.inStratum d r q)
    (hi : I.card = d) (hs : A.Selected p I) (ht : p.1 = q.1)
    (hh : ∀ i : ↥I, p.2 i = q.2 i) : p = q := by
  obtain ⟨t, g⟩ := p
  obtain ⟨t', h⟩ := q
  change t = t' at ht
  subst t'
  let j : Option ↥I → Option (Fin m) := Option.map Subtype.val
  have hD (i : ↥I) : A.D t g i = A.D t h i := by
    funext k
    have hi' : g i = h i := hh i
    simp [D, hi']
  have hC : (A.C t g).submatrix j id = (A.C t h).submatrix j id := by
    ext i k
    cases i with
    | none => rfl
    | some a => exact congrFun (hD a) k
  have hsel : A.Selected (t, h) I := by
    change LinearIndependent K ((A.C t h).submatrix j id).row
    rw [← hC]
    exact hs
  obtain ⟨u, x, y, hu, hx, hy, hex, hey, hn⟩ := hp.2.2
  obtain ⟨v, x', y', hv, hx', hy', hex', hey', _⟩ := hq.2.2
  have huv : u = v := funext fun i => frobenius_inj K 2 ((hu i).trans (hv i).symm)
  subst v
  have transfer (z z' : Fin n → K) (hz : (∑ i, z i) = 0) (hz' : (∑ i, z' i) = 0)
      (he : A.D t g *ᵥ z = A.D t h *ᵥ z') : A.D t g *ᵥ z = A.D t h *ᵥ z := by
    refine he.trans (Selected.extend_eq A hq hi hsel hz' hz ?_)
    intro i
    change (A.D t h *ᵥ z') i = (A.D t h *ᵥ z) i
    rw [← he]
    exact congrArg (fun w => w ⬝ᵥ z) (hD i)
  have hexh := transfer x x' hx hx' (hex.trans hex'.symm)
  have heyh := transfer y y' hy hy' (hey.trans hey'.symm)
  refine Prod.ext rfl ?_
  funext l
  exact (hn l).elim (D_component A hexh) (D_component A heyh)

#print axioms selectRows
#print axioms Selected.extend_eq
#print axioms D_component
#print axioms selected_unique

end Char2Symplectic.Universal.Frequency.Pencil

