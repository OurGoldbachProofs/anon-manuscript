import ZariskiCancellationCharZeroDimThree.ZczLChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [IsDomain A]
variable {D : Derivation k A A} {B : Subalgebra k A}

/-- Intersection of two principal charts, with primality required only
inside B. No factoriality is needed in the ambient algebra. -/
theorem chart_descent {a d : B} {x : A} {m n : ℕ}
    (hp : Prime a) (hnd : ¬ a ∣ d) (ha : (a : A) ^ m * x ∈ B)
    (hd : (d : A) ^ n * x ∈ B) : x ∈ B := by
  induction m with
  | zero => rwa [pow_zero, one_mul] at ha
  | succ m ih =>
    let w : B := ⟨_, ha⟩
    let y : B := ⟨_, hd⟩
    have he : a ∣ d ^ n * w := by
      refine ⟨a ^ m * y, ?_⟩
      apply Subtype.ext
      change (d : A) ^ n * ((a : A) ^ (m + 1) * x) =
        (a : A) * ((a : A) ^ m * ((d : A) ^ n * x))
      ring
    obtain ⟨z, hz⟩ := (hp.dvd_or_dvd he).resolve_left (fun h => hnd (hp.dvd_of_dvd_pow h))
    have hn : (a : A) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
    have heq : (a : A) ^ m * x = (z : A) := by
      apply mul_left_cancel₀ hn
      rw [← mul_assoc, ← pow_succ']
      exact congrArg Subtype.val hz
    apply ih
    rw [heq]
    exact z.property

variable [CharZero k]

/-- For a derivation fixing the first column a,d of a determinant-one
matrix and moving the second column b,c, the two charts give exactly
the constant subalgebra B. -/
theorem determinant_kernel {a d : B} {b c : A}
    (hB : B ≤ lndKer D) (hp : Prime a) (hnd : ¬ a ∣ d)
    (hb : D b ≠ 0) (hc : D c ≠ 0) (h : (a : A) * c - b * (d : A) = 1)
    (hg : Algebra.adjoin k ((B : Set A) ∪ {b, c}) = ⊤) :
    lndKer D = B := by
  apply le_antisymm _ hB
  intro x hx
  have h₁ : (a : A) * c = ((1 : B) : A) + (d : A) * b := by
    rw [mul_comm (d : A)]
    exact sub_eq_iff_eq_add.mp h
  have h₂ : (d : A) * b = ((-1 : B) : A) + (a : A) * c := by
    rw [Subalgebra.coe_neg, h₁]
    ring
  obtain ⟨i, hi⟩ := chart_fixed hB hb ((mem_lndKer D x).mp hx) h₁ hg
  obtain ⟨j, hj⟩ := chart_fixed hB hc ((mem_lndKer D x).mp hx) h₂
    (by rw [Set.pair_comm]; exact hg)
  exact chart_descent hp hnd hi hj

end ZariskiCancellationCharZeroDimThree
