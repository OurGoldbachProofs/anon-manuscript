module

public import CharTwoPadicLittlewoodNumberWalls.PlwPade
public import CharTwoPadicLittlewoodNumberWalls.PlwCross

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

/-- Tail starting at any integral index. -/
def tailAt (S : ℤ → K) (s : ℤ) : ℕ → K := fun i => S (s+i)

/-- Upper left entry in usual row d, column s+d. -/
def Square (S : ℤ → K) (s : ℤ) (d w : ℕ) : Prop :=
  ∀ a b : ℕ, a < w → b < w → wall S (d+a+1) (s+d+b) = 0

theorem wall_hankel (S : ℤ → K) (s : ℤ) (d : ℕ) :
    wall S (d+1) (s+d) =
      ((Equiv.Perm.sign (Fin.revPerm (n := d+1)) : ℤ) : K) *
        (Hankel (tailAt S s) (d+1)).det := by
  rw [← Matrix.det_permute']
  unfold wall
  congr 1
  ext i j
  change S (s+d+i.val-j.val) = S (s + ((i.val + j.rev.val : ℕ) : ℤ))
  rw [Fin.val_rev]
  congr 1
  omega

theorem square_gap {S : ℤ → K} {s : ℤ} {d w : ℕ} (h : Square S s d w) :
    Gap (tailAt S s) d w := by
  intro a ha
  have e := h a a ha ha
  rw [add_assoc s, ← Nat.cast_add, wall_hankel] at e
  exact (mul_eq_zero.mp e).resolve_left (by
    have hu := (Equiv.Perm.sign (Fin.revPerm (n := d+a+1))).isUnit
    exact (hu.map (Int.castRingHom K)).ne_zero)

/-- Translate a kernel vector into a wider block, with zeros at both ends. -/
theorem pad_kernel {n m : ℕ} (f : Fin n → Fin m) (hf : Function.Injective f)
    (M : Matrix (Fin m) (Fin m) K) (q : Fin n → K) (hq : q ≠ 0)
    (h : ∀ i, ∑ j, M i (f j) * q j = 0) : M.det = 0 := by
  classical
  let v : Fin m → K := fun k => ∑ j, if f j = k then q j else 0
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, ?_, funext fun i => ?_⟩
  · intro hv
    apply hq
    funext j
    have e := congrFun hv (f j)
    simpa [v, hf.eq_iff] using e
  · change ∑ k, M i k * v k = 0
    simp only [v, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h i

theorem bad_square {S : ℤ → K} {s : ℤ} {d w : ℕ} (h : Bad (tailAt S s) d w) :
    Square S s d w := by
  obtain ⟨q, hq, hz⟩ := h
  intro a b ha hb
  let f : Fin (d+1) → Fin (d+a+1) := fun j => ⟨d-j.val+min a b, by omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have eq : d-i.val+min a b = d-j.val+min a b := congrArg Fin.val e
    exact Fin.ext (by omega)
  apply pad_kernel f hf _ q hq
  intro i
  let r := b - min a b + i.val
  rw [← hz r (by unfold r; omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change S (s+d+b+i.val-((d-j.val+min a b : ℕ) : ℤ)) * q j =
      S (s+((r+j.val : ℕ) : ℤ)) * q j
  unfold r
  congr 2
  omega

theorem bounded_iff_no_bad {S : ℕ → K} {w : ℕ} :
    Bounded S w ↔ ∀ s d : ℕ, ¬ Bad (fun n => S (s+n)) d w := by
  unfold Bounded Bad coeff
  simp only [Nat.add_assoc]
  constructor
  · rintro h s d ⟨q, hq, hz⟩
    obtain ⟨i, hi, he⟩ := h s d q hq
    exact he (hz i hi)
  · intro h s d q hq
    by_contra! he
    exact h s d ⟨q, hq, he⟩

theorem bounded_iff_squares {S : ℤ → K} {w : ℕ} (hw : 0 < w) :
    Bounded (tailAt S 0) w ↔ ∀ s d : ℕ, ¬ Square S s d w := by
  rw [bounded_iff_no_bad]
  have e (s : ℕ) : (fun n => tailAt S 0 (s+n)) = tailAt S s := by
    funext n
    simp [tailAt]
  simp only [e]
  constructor
  · intro h s d hs
    obtain ⟨k, _, hk⟩ := gap_to_bad hw (square_gap hs)
    exact h s k hk
  · exact fun h s d hb => h s d (bad_square hb)

theorem bounded_iff_gaps {S : ℤ → K} {w : ℕ} (hw : 0 < w) :
    Bounded (tailAt S 0) w ↔ ∀ s d : ℕ, ¬ Gap (tailAt S s) d w := by
  rw [bounded_iff_squares hw]
  constructor
  · intro h s d hg
    obtain ⟨k, _, hk⟩ := gap_to_bad hw hg
    exact h s k (bad_square hk)
  · exact fun h s d hs => h s d (square_gap hs)

end Plw
