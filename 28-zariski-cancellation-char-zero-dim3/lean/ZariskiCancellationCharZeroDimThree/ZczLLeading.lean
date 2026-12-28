import ZariskiCancellationCharZeroDimThree.ZczLLeibniz

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {D E : Derivation k A A} {F H : ℤ → AddSubgroup A} {e : ℤ}

/-- Leading components commute with iteration up to the next lower
filtration level, including for negative weights. H records homogeneous
pieces, F the increasing filtration. -/
theorem leading_iterate
    (hD : ∀ (i : ℤ) (x : A), x ∈ F i → D x ∈ F (i + e))
    (hE : ∀ (i : ℤ) (x : A), x ∈ H i → E x ∈ H (i + e))
    (hl : ∀ (i : ℤ) (x : A), x ∈ H i → D x - E x ∈ F (i - 1 + e))
    {i : ℤ} {x y : A} (hy : y ∈ H i) (hx : x - y ∈ F (i - 1)) (n : ℕ) :
    (E^[n]) y ∈ H (i + n * e) ∧
      (D^[n]) x - (E^[n]) y ∈ F (i + n * e - 1) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero]; exact ⟨hy, hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ,
      add_mul, one_mul, ← add_assoc]
    refine ⟨hE _ _ ih.1, ?_⟩
    have ha := hD _ _ ih.2
    rw [map_sub] at ha
    have hb := (F _).add_mem ha (hl _ _ ih.1)
    rw [sub_add_sub_cancel, sub_add_eq_add_sub] at hb
    exact hb

/-- Vanishing after n steps descends to the homogeneous leading term. -/
theorem leading_kill
    (hD : ∀ (i : ℤ) (x : A), x ∈ F i → D x ∈ F (i + e))
    (hE : ∀ (i : ℤ) (x : A), x ∈ H i → E x ∈ H (i + e))
    (hl : ∀ (i : ℤ) (x : A), x ∈ H i → D x - E x ∈ F (i - 1 + e))
    (hs : ∀ (i : ℤ) (x : A), x ∈ H i → x ∈ F (i - 1) → x = 0)
    {i : ℤ} {x y : A} (hy : y ∈ H i) (hx : x - y ∈ F (i - 1)) {n : ℕ}
    (hz : (D^[n]) x = 0) : (E^[n]) y = 0 := by
  obtain ⟨h, hf⟩ := leading_iterate hD hE hl hy hx n
  rw [hz, zero_sub] at hf
  exact hs _ _ h ((F _).neg_mem_iff.mp hf)

/-- Local nilpotence of the highest component requires only that
homogeneous elements generate as an algebra. -/
theorem leading_isLND
    (hD : ∀ (i : ℤ) (x : A), x ∈ F i → D x ∈ F (i + e))
    (hE : ∀ (i : ℤ) (x : A), x ∈ H i → E x ∈ H (i + e))
    (hl : ∀ (i : ℤ) (x : A), x ∈ H i → D x - E x ∈ F (i - 1 + e))
    (hs : ∀ (i : ℤ) (x : A), x ∈ H i → x ∈ F (i - 1) → x = 0)
    (hg : Algebra.adjoin k {x : A | ∃ i, x ∈ H i} = ⊤) (hd : IsLND D) :
    IsLND E := by
  intro x
  have hx : x ∈ Algebra.adjoin k {x : A | ∃ i, x ∈ H i} := by rw [hg]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, hi⟩ := hy
    obtain ⟨n, hn⟩ := hd y
    exact ⟨n, leading_kill hD hE hl hs hi (by rw [sub_self]; exact (F _).zero_mem) hn⟩
  | algebraMap r => exact ⟨1, E.map_algebraMap r⟩
  | add _ _ _ _ ha hb => exact lnd_add_killed ha hb
  | mul _ _ _ _ ha hb => exact lnd_mul_killed ha hb

end ZariskiCancellationCharZeroDimThree
