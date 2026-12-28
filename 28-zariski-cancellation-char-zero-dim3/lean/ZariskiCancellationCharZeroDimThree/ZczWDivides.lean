import ZariskiCancellationCharZeroDimThree.ZczWDilation
import ZariskiCancellationCharZeroDimThree.ZczWScalars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
theorem unit_cancel {A : Type} [CommRing A] [Algebra k A] (r : kˣ) (a : A) (n : ℕ) :
    algebraMap k A (r:k)^n * (algebraMap k A (↑(r⁻¹):k)^n * a) = a := by
  rw [← mul_assoc, ← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow, one_mul]

theorem below_zero {a : R k} 
    (h : ∀ u : kˣ, dil u a = algebraMap k (R k) (↑(u⁻¹):k) * a) : X k ∣ a := by
  let I := Ideal.span {X k}
  let q : R k →ₐ[k] (R k ⧸ I) := Ideal.Quotient.mkₐ k I
  have hv : q (X k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have g : ∀ b : R k, Danielewski.Extends fun u : kˣ => q (dil u b) := by
    refine inductionR k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c
      exact ⟨Polynomial.C (q (algebraMap k _ c)), fun _ => by simp⟩
    · exact ⟨Polynomial.X * Polynomial.C (q (P k)), fun _ => by simp [Danielewski.scalar]; ring⟩
    · exact ⟨0, fun _ => by simp [hv]; ring⟩
    · exact ⟨Polynomial.C (q (Y k)), fun _ => by simp⟩
    · exact ⟨Polynomial.X^2 * Polynomial.C (q (Z k)), fun _ => by simp [Danielewski.scalar]; ring⟩
    · exact ⟨Polynomial.C (q (T k)), fun _ => by simp⟩
    · intro b c hb hc
      simpa only [map_add] using Danielewski.extends_add hb hc
    · intro b c hb hc
      simpa only [map_mul] using Danielewski.extends_mul hb hc
  obtain ⟨p,hp⟩ := g a
  suffices q a = 0 from Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  apply pole_zero (k := k) (n := 0) (p := p)
  intro r
  rw [pow_one, show p.eval (algebraMap k _ (r:k)) = q (dil r a) from hp r, h,
    map_mul, AlgHom.commutes]
  simpa only [pow_one] using unit_cancel r (q a) 1

theorem above_zero {a : R k} (n : ℕ)
    (h : ∀ u : kˣ, dil u a = (algebraMap k (R k) (u:k))^(n+1) * a) : z k ∣ spec k a := by
  let I := Ideal.span {z k}
  let q : B k →ₐ[k] (B k ⧸ I) := Ideal.Quotient.mkₐ k I
  have hv : q (z k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have g : ∀ b : R k, Danielewski.Extends fun u : kˣ => q (spec k (dil u⁻¹ b)) := by
    refine inductionR k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c
      exact ⟨Polynomial.C (q (algebraMap k _ c)), fun _ => by simp⟩
    · exact ⟨0, fun _ => by simp⟩
    · exact ⟨Polynomial.X * Polynomial.C (q (x k)), fun _ => by simp [Danielewski.scalar]; ring⟩
    · exact ⟨Polynomial.C (q (y k)), fun _ => by simp⟩
    · exact ⟨0, fun _ => by simp [hv]; ring⟩
    · exact ⟨Polynomial.C (q (t k)), fun _ => by simp⟩
    · intro b c hb hc
      simpa only [map_add] using Danielewski.extends_add hb hc
    · intro b c hb hc
      simpa only [map_mul] using Danielewski.extends_mul hb hc
  obtain ⟨p,hp⟩ := g a
  suffices q (spec k a) = 0 from Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  apply pole_zero (k := k) (n := n) (p := p)
  intro r
  rw [show p.eval (algebraMap k _ (r:k)) = q (spec k (dil r⁻¹ a)) from hp r, h,
    map_mul, map_pow, AlgHom.commutes, map_mul, map_pow, AlgHom.commutes]
  exact unit_cancel r (q (spec k a)) (n+1)

end

end ZariskiCancellationCharZeroDimThree.Rees
