import ZariskiCancellationCharZeroDimThree.ZczRCritical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

/-- Family with the Russell cubic at exponents 2,2,3. -/
noncomputable def resCubicFamily (k : Type) [CommRing k] (m a b : ℕ) :
    MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 ^ m * MvPolynomial.X 1 + MvPolynomial.X 2 ^ a +
    MvPolynomial.X 3 ^ b + MvPolynomial.X 0

theorem res_cubic_relation (m a b : ℕ) (v : Fin 4 → R) :
    MvPolynomial.aeval v (resCubicFamily k m a b) = 0 ↔
      v 0 ^ m * v 1 + v 2 ^ a + v 3 ^ b + v 0 = 0 := by
  simp only [resCubicFamily, map_add, map_mul, map_pow, MvPolynomial.aeval_X]

theorem res_cubic_must_move_x [Nontrivial k] {σ : Type} {m a b : ℕ}
    (hm : 0 < m) (ha : 1 < a) (hb : 1 < b)
    (e : Charts.Cyl (resCubicFamily k m a b) ≃ₐ[k] MvPolynomial σ k)
    (i : σ) : e (Charts.base (resCubicFamily k m a b) 0) ≠ MvPolynomial.X i := by
  let h := resCubicFamily k m a b
  let v := Charts.base h
  have hz : MvPolynomial.aeval (fun _ => (0 : k)) h = 0 := by
    rw [res_cubic_relation]
    simp only [zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0),
      mul_zero, add_zero]
  let f := Charts.cylPoint (fun _ => (0 : k)) hz 0
  have hv (j : Fin 4) : f (v j) = 0 := Charts.cylPoint_base _ hz 0 j
  exact res_coordinate_critical f hm ha hb (hv 0) (hv 1) (hv 2) (hv 3)
    ((res_cubic_relation (k := k) m a b v).mp (Charts.base_zero h)) e i

/-- Even composing a hypothetical cylinder isomorphism with an
arbitrary affine-space automorphism cannot turn the cubic x into a variable. -/
theorem res_russell_no_rectification [Nontrivial k] {σ : Type}
    (e : Cubic.A k ≃ₐ[k] MvPolynomial σ k)
    (F : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (i : σ) :
    F (e (Cubic.x k)) ≠ MvPolynomial.X i :=
  res_cubic_must_move_x (m := 2) (a := 2) (b := 3) (by decide) (by decide) (by decide)
    (e.trans F) i

end ZariskiCancellationCharZeroDimThree
