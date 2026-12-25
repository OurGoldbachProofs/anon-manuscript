import AffineShiftedStrip.PrimePowerChain
import AffineShiftedStrip.KlPolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Deletion
open Finset Polynomial Kloosterman
noncomputable section

/-- Odd residue characteristic and existence of all depth levels. -/
structure OddChain (R : Type) [CommRing R] [Fintype R] extends Chain R where
  detects : ∀ x, v x = e ↔ x = 0
  two : v 2 = 0
  levels : ∀ i ≤ e, ∃ x, v x = i

def fromTower {O : Type} [CommRing O] [IsDomain O] {p : O} {q : ℕ}
    {S : ℕ → Type} [∀ e, CommRing (S e)] [∀ e, Fintype (S e)]
    (D : Tower p q S) (h : ¬ p ∣ 2) (e : ℕ) : OddChain (S e) where
  toChain := D.chain e
  detects := D.detects e
  two := by
    change D.val e 2 = 0
    rw [← map_ofNat (D.red e) 2,D.val_red]
    by_contra! t
    have hd := ((Tower.depth_iff (p:=p) e 1 2).mp (Nat.one_le_iff_ne_zero.mpr t)).2
    exact h (by simpa using hd)
  levels i hi := ⟨_,D.power_val e i hi⟩

def ternary (e : ℕ) : OddChain (ZMod (3^e)) :=
  fromTower ternaryTower (by decide) e

def polynomial {p : (ZMod 3)[X]} (hm : p.Monic) (hp : Irreducible p) (e : ℕ) :
    letI := polyFinite hm
    OddChain (AdjoinRoot (p^e)) := by
  letI := polyFinite hm
  refine fromTower (polynomialTower hm hp) ?_ e
  intro d
  exact hp.not_isUnit (isUnit_of_dvd_unit d (by
    simpa only [map_ofNat] using (show IsUnit (2 : ZMod 3) by decide).map Polynomial.C))

namespace OddChain
variable {R : Type} [CommRing R] [Fintype R] (C : OddChain R)

def N : ℝ := Fintype.card R
def Q : ℝ := C.q
def loss (c : R) : ℝ := C.Q ^ min (C.e/2) (C.v c)

theorem Qle : 1 ≤ C.Q := by unfold Q; exact_mod_cast (show 1 ≤ C.q from C.hq)
theorem sizeR : N (R:=R) = C.Q ^ C.e := by simp [N,Q,C.size]
theorem bounded (x : R) : C.v x ≤ C.e := by
  have h := C.mul x 1
  rw [mul_one] at h
  exact h.trans_le (min_le_left _ _)

theorem diff (x y : R) : min (C.v x) (C.v y) ≤ C.v (x-y) := by
  let m := min (C.v x) (C.v y)
  obtain ⟨a,ha⟩ := C.levels (C.e-m) (Nat.sub_le _ _)
  have hx : a*x = 0 := (C.detects _).mp (by rw [C.mul,ha]; unfold m; omega)
  have hy : a*y = 0 := (C.detects _).mp (by rw [C.mul,ha]; unfold m; omega)
  have h := (C.detects (a*(x-y))).mpr (by rw [mul_sub,hx,hy,sub_self])
  rw [C.mul,ha] at h
  unfold m at h
  have := C.bounded x
  omega

theorem plus (x y : R) : min (C.v x) (C.v y) ≤ C.v (x+y) := by
  have h := C.diff x (-y)
  rw [sub_neg_eq_add] at h
  have n := C.diff 0 y
  rw [C.zero,zero_sub,min_eq_right (C.bounded y)] at n
  omega

theorem shift_val {x d : R} (h : C.v x < C.v d) : C.v (x+d) = C.v x := by
  have a := C.plus x d
  have b := C.diff (x+d) d
  rw [add_sub_cancel_right] at b
  omega

theorem square_depth (x y : R) (k : ℕ) (h : k ≤ C.v (x^2-y^2)) :
    k - min (k/2) (C.v y) ≤ C.v (x-y) ∨ k - min (k/2) (C.v y) ≤ C.v (x+y) := by
  rw [sq_sub_sq,C.mul] at h
  have b := C.diff (x+y) (x-y)
  rw [show x+y-(x-y) = 2*y by ring,C.mul,C.two] at b
  omega

variable [DecidableEq R]
theorem square_count (y : R) (k : ℕ) (hk : k ≤ C.e) :
    #{x | k ≤ C.v (x^2-y^2)} ≤ 2*C.q^(C.e-k+min (k/2) (C.v y)) := by
  let j := k - min (k/2) (C.v y)
  let A : Finset R := {x : R | j ≤ C.v x}
  have ha : #A = C.q^(C.e-k+min (k/2) (C.v y)) := by
    rw [show C.e-k+min (k/2) (C.v y) = C.e-j by unfold j; omega]
    exact C.count _ (by unfold j; omega)
  have sub : ({x : R | k ≤ C.v (x^2-y^2)} : Finset R) ⊆ A.image (·+y) ∪ A.image (·-y) := by
    intro x hx
    apply mem_union.mpr
    rcases C.square_depth x y k (mem_filter.mp hx).2 with h|h
    · exact Or.inl (mem_image.mpr ⟨x-y,mem_filter.mpr ⟨mem_univ _,h⟩,sub_add_cancel _ _⟩)
    · exact Or.inr (mem_image.mpr ⟨x+y,mem_filter.mpr ⟨mem_univ _,h⟩,add_sub_cancel_right _ _⟩)
  rw [two_mul,← ha]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))


theorem fibers (s : Finset R) (w : ℕ) (hw : ∀ x ∈ s, C.v x ≤ w) (z : R) :
    #{x ∈ s | x^2 = z} ≤ 2*C.q^w := by
  by_cases h : ∃ y ∈ s, y^2 = z
  · obtain ⟨y,hy,rfl⟩ := h
    have hb := C.square_count y C.e le_rfl
    rw [Nat.sub_self,zero_add] at hb
    refine le_trans ?_ (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.hq
      ((min_le_right _ _).trans (hw y hy)))))
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hx).2,sub_self,C.zero]⟩
  simp only [not_exists,not_and] at h
  rw [filter_false_of_mem h,card_empty]
  exact Nat.zero_le _

end OddChain
end
end AffineShiftedStrip.Deletion
