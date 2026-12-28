import ZariskiCancellationCharZeroDimThree.ZczKInduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {D : Vec K R} {a b : R}

theorem Dies.back (h : Dies D (D a)) : Dies D a := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, by rw [Function.iterate_succ_apply, hn]⟩

theorem Dies.zero (h : D a = 0) : Dies D a := ⟨1,h⟩

theorem Dies.nat (n : ℕ) : Dies D (n : R) := Dies.zero (D.map_natCast n)

theorem Dies.num (n : ℕ) [n.AtLeastTwo] : Dies D (OfNat.ofNat n : R) := Dies.nat n

theorem Dies.one : Dies D 1 := Dies.zero D.map_one_eq_zero

theorem Dies.neg (ha : Dies D a) : Dies D (-a) := by
  have hn : Dies D (-1) := Dies.zero (by simp)
  simpa only [neg_mul, one_mul] using hn.mul ha

theorem Dies.sub (ha : Dies D a) (hb : Dies D b) : Dies D (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Dies.pow (ha : Dies D a) (n : ℕ) : Dies D (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Dies.one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

end

end ZariskiCancellationCharZeroDimThree.Cubic
