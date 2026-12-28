import ZariskiCancellationCharZeroDimThree.ZczVPromotion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable {k : Type} [Field k]
variable (D : Derivation k (Cubic.Three k) (Cubic.Three k))

theorem realize_X : ∃ n, RealizedAt (fun u => D (atUnit k u (X k))) n := by
  obtain ⟨n, a, ha⟩ := realize_base (D (X₀ k))
  refine ⟨n+1, a, fun u => ?_⟩
  dsimp only
  rw [atUnit_X, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul, ha, pow_succ, mul_assoc, ← mul_assoc (algebraMap k _ (u : k)), parameter_inv,
    one_mul]

theorem realize_Y : ∃ n, RealizedAt (fun u => D (atUnit k u (Y k))) n := by
  simp only [atUnit_Y]
  exact realize_base (D (Y₀ k))

theorem realize_Z : ∃ n, RealizedAt (fun u => D (atUnit k u (Z k))) n := by
  obtain ⟨n, a, ha⟩ := realize_base (D (Z₀ k))
  refine ⟨n, a * P k ^ 2, fun u => ?_⟩
  have h0 : D (algebraMap k (Cubic.Three k) (u : k) ^ 2) = 0 := by
    rw [← map_pow, Derivation.map_algebraMap]
  dsimp only
  rw [atUnit_Z, Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, map_mul, map_pow,
    atUnit_P, ha]
  ring

theorem realize_T : ∃ n, RealizedAt (fun u => D (atUnit k u (T k))) n := by
  simp only [atUnit_T]
  exact realize_base (D (T₀ k))

theorem realize_derivative_mul {e : ℕ} {a b : R k}
    (ha : RealizedAt (fun u => D (atUnit k u a)) e)
    (hb : RealizedAt (fun u => D (atUnit k u b)) e) :
    RealizedAt (fun u => D (atUnit k u (a*b))) e := by
  have he := realize_sum (realize_product (realize_image a) hb)
    (realize_product (realize_image b) ha)
  simpa only [Nat.zero_add, map_mul, Derivation.leibniz, smul_eq_mul] using he

/-- Choose one common denominator on the generators. The product rule prevents
this denominator from growing when the input degree grows. -/
theorem common_order :
    ∃ e, ∀ a : R k, RealizedAt (fun u => D (atUnit k u a)) e := by
  obtain ⟨p,hx⟩ := realize_X D
  obtain ⟨q,hy⟩ := realize_Y D
  obtain ⟨r,hz⟩ := realize_Z D
  obtain ⟨s,ht⟩ := realize_T D
  let e := p+q+r+s
  refine ⟨e, inductionR k (fun a => RealizedAt (fun u => D (atUnit k u a)) e)
    ?_ ?_ (raise_order hx ?_) (raise_order hy ?_) (raise_order hz ?_) (raise_order ht ?_)
    ?_ (fun _ _ => realize_derivative_mul D)⟩
  · intro c
    exact ⟨0, fun u => by simp only [map_zero, AlgHom.commutes, Derivation.map_algebraMap, mul_zero]⟩
  · exact ⟨0, fun u => by simp only [map_zero, atUnit_P, Derivation.map_algebraMap, mul_zero]⟩
  · unfold e; omega
  · unfold e; omega
  · unfold e; omega
  · unfold e; omega
  · intro a b ha hb
    simpa only [map_add] using realize_sum ha hb

end ZariskiCancellationCharZeroDimThree.Rees
