import AlgebraicLifting.Macaulay.Toggle

/-! Exceptional summands of the two parity matrices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R] {o : Order n} {b : Bool}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

abbrev Tip (d : Fin n → ℕ) (o : Order n) (b : Bool) := {p : Free d o b // leftover p}

theorem odd_nonempty (p : Free d o true) : marks p ≠ ∅ := by
  intro h
  have hh : (marks p).card % 2 = 1 := p.val.property.2
  simp [h] at hh

theorem tip_normal (p : Tip d o true) : nonreduced (row p.val) :=
  has_mark p.val (fun h _ => odd_nonempty _ h)

def baseEquiv (d : Fin n → ℕ) (o : Order n) : Tip d o false ≃ Rows d where
  toFun p := row p.val
  invFun s := ⟨⟨⟨(s,∅),empty_subset _,rfl⟩,notMem_empty _⟩,rfl⟩
  left_inv p := Subtype.ext (free_ext rfl (Eq.symm p.property))
  right_inv _ := rfl

def tipEquiv (d : Fin n → ℕ) (o : Order n) :
    Tip d o true ≃ {s : Rows d // nonreduced s} where
  toFun p := ⟨row p.val,tip_normal p⟩
  invFun s := ⟨⟨⟨(s.val,{lastHit o s.val}),singleton_subset_iff.mpr (last_mem o _),
    by simp⟩, fun h => ((first_ne_last o _).mpr s.property) (mem_singleton.mp h)⟩,rfl⟩
  left_inv p := Subtype.ext (free_ext rfl (Eq.symm p.property))
  right_inv _ := rfl

def correction (d : Fin n → ℕ) (o : Order n) (b : Bool) (f : Fin n → Form n R) :=
  (tiled d o b f).toSquareBlockProp (fun p => ¬ leftover p)

theorem even_tiles (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :
    (tiled d o false f).det = (matrixFor d o f).det * (correction d o false f).det := by
  have he : (tiled d o false f).toSquareBlockProp leftover =
      (matrixFor d o f).submatrix (baseEquiv d o) (baseEquiv d o) := by
    ext p q
    exact ite_eq_left ((show marks p.val = ∅ from p.property).trans
      (show marks q.val = ∅ from q.property).symm)
  rw [twoBlockTriangular_det' _ leftover,he,det_submatrix_equiv_self]
  · rfl
  intro i hi j hj
  apply ite_eq_right
  intro h
  exact hj (show marks j = ∅ from h.symm.trans hi)

def reverseLast (o : Order n) (s : Rows d) := n - (o (lastHit o s)).val

theorem rev_le {s t : Rows d} (h : o (lastHit o t) ≤ o (lastHit o s)) :
    reverseLast o s ≤ reverseLast o t := Nat.sub_le_sub_left h _

theorem rev_eq {s t : Rows d} (h : reverseLast o s = reverseLast o t) :
    lastHit o s = lastHit o t := by
  unfold reverseLast at h
  apply o.injective
  exact Fin.ext (by omega)

theorem tip_det (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :
    ((tiled d o true f).toSquareBlockProp leftover).det = (minorFor d o f).det := by
  rw [← det_submatrix_equiv_self (tipEquiv d o)]
  apply triangular_det (fun p => reverseLast o (row p.val))
  · exact fun _ q h => rev_le (last_mono (odd_nonempty q.val) h)
  · exact fun _ q h => rev_le (last_weight o (tip_normal q) h)
  intro p q he
  apply ite_eq_left
  have hx : marks p.val = {lastHit o (row p.val)} := p.property
  rw [hx,rev_eq he]
  exact Eq.symm q.property

theorem odd_tiles (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :
    (tiled d o true f).det = (minorFor d o f).det * (correction d o true f).det := by
  rw [twoBlockTriangular_det' _ leftover,tip_det]
  · rfl
  intro p hp q hq
  by_contra hn
  have hm : marks q = {lastHit o (row p)} := (tiled_same hn).symm.trans hp
  have hle := last_mono (odd_nonempty q) hn
  have hj : lastHit o (row p) ∈ marks q := hm.symm ▸ mem_singleton_self _
  have hh := o.injective (le_antisymm hle (le_last o (q.val.property.1 hj)))
  rw [← hh] at hm
  exact hq hm

end AlgebraicLifting.Macaulay
