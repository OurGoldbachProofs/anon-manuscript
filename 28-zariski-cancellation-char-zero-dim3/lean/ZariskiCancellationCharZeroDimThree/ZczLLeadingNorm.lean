import ZariskiCancellationCharZeroDimThree.ZczLLeading

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {D E : Derivation k A A} {F H : ℤ → AddSubgroup A} {e : ℤ}

/-- The second grading in the determinant construction has weights
0, -3w, 3w, 2w on a,b,d,ψ respectively. Hence the lower term a³b
cannot contribute to the leading square of the derivation. -/
theorem leading_norm
    (hD : ∀ (i : ℤ) (x : A), x ∈ F i → D x ∈ F (i + e))
    (hE : ∀ (i : ℤ) (x : A), x ∈ H i → E x ∈ H (i + e))
    (hl : ∀ (i : ℤ) (x : A), x ∈ H i → D x - E x ∈ F (i - 1 + e))
    (hs : ∀ (i : ℤ) (x : A), x ∈ H i → x ∈ F (i - 1) → x = 0)
    (hf : ∀ i j : ℤ, i ≤ j → H i ≤ F j)
    (hm : ∀ (i j : ℤ) (x y : A), x ∈ H i → y ∈ H j → x * y ∈ H (i + j))
    {w : ℤ} (hw : 0 < w) {a b d ψ : A}
    (ha : a ∈ H 0) (hb : b ∈ H (-3 * w)) (hd : d ∈ H (3 * w)) (hψ : ψ ∈ H (2 * w))
    (hv : D (D (a ^ 3 * b - a ^ 2 * ψ ^ 3 - d ^ 2)) = 0) :
    E (E (d ^ 2 + a ^ 2 * ψ ^ 3)) = 0 := by
  have ha2 : a ^ 2 ∈ H 0 := by rw [sq]; exact hm 0 0 a a ha ha
  have ha3 : a ^ 3 ∈ H 0 := by rw [pow_succ]; exact hm 0 0 _ a ha2 ha
  have hψ3 : ψ ^ 3 ∈ H (6 * w) := by
    rw [pow_succ, sq, show 6 * w = 2 * w + 2 * w + 2 * w by omega]
    exact hm _ _ _ _ (hm _ _ _ _ hψ hψ) hψ
  have hd2 : d ^ 2 ∈ H (6 * w) := by
    rw [sq, show 6 * w = 3 * w + 3 * w by omega]
    exact hm _ _ _ _ hd hd
  have hy : d ^ 2 + a ^ 2 * ψ ^ 3 ∈ H (6 * w) :=
    (H _).add_mem hd2 (by simpa only [zero_add] using hm _ _ _ _ ha2 hψ3)
  have hx : d ^ 2 + a ^ 2 * ψ ^ 3 - a ^ 3 * b - (d ^ 2 + a ^ 2 * ψ ^ 3) ∈
      F (6 * w - 1) := by
    rw [sub_right_comm, sub_self, zero_sub]
    exact (F _).neg_mem (hf _ _ (by omega : 0 + -3 * w ≤ 6 * w - 1) (hm _ _ _ _ ha3 hb))
  have hkill : (D^[2]) (d ^ 2 + a ^ 2 * ψ ^ 3 - a ^ 3 * b) = 0 := by
    rw [add_comm, ← neg_sub, ← sub_sub, Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_zero_apply, map_neg, map_neg, hv, neg_zero]
  exact leading_kill hD hE hl hs hy hx hkill

/-- A leading component realizing a sharp filtration jump is nonzero. -/
theorem leading_ne_zero
    (hl : ∀ (i : ℤ) (x : A), x ∈ H i → D x - E x ∈ F (i - 1 + e))
    {i : ℤ} {x : A} (hx : x ∈ H i) (hn : D x ∉ F (i - 1 + e)) : E ≠ 0 := by
  intro hz
  have hh := hl i x hx
  rw [hz, show (0 : Derivation k A A) x = 0 from rfl, sub_zero] at hh
  exact hn hh

end ZariskiCancellationCharZeroDimThree
