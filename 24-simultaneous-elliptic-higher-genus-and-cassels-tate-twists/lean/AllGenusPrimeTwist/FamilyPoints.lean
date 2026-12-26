import AllGenusPrimeTwist.DyadicSamples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! These are actual dyadic affine points for the leading coefficient three. -/
namespace AllGenusPrimeTwist.Sample
open Family Finset
variable {g : ℕ}

def rhs (g : ℕ) (f : ℕ → ℕ) (x : ℤ) : ℤ :=
  3*(x-f 0)*∏ k : Fin g, (x-f (left k))*(x-f (right k))

theorem all_factors (f : ℕ → ℕ) (h : pattern g f) (i : Fin g) (j : Fin 4) :
    represents (3^(2*g) * rhs g f (abscissa i j))
      (u j * ∏ k : Fin g, formL i k j * formR i k j) := by
  have eq : 3^(2*g) * rhs g f (abscissa i j) =
      factor f i j 0 * ∏ k : Fin g, factor f i j (left k)*factor f i j (right k) := by
    have pair (k : Fin g) : factor f i j (left k)*factor f i j (right k) =
        3^2*((abscissa i j-f (left k))*(abscissa i j-f (right k))) := by unfold factor; ring
    simp_rw [pair]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
    unfold factor rhs
    ring
  rw [eq]
  exact paired (base f h i j) (many _ _ _ (fun k _ =>
    paired (columns f h i k j).1 (columns f h i k j).2))

theorem square_label (i : Fin g) (j : Fin 4) :
    ∃ c : ℤ, c ≠ 0 ∧ u j * (∏ k : Fin g, formL i k j * formR i k j) = c^2 := by
  let P := univ.erase i
  have nz (k : Fin g) (hk : k ∈ P) : formL i k j ≠ 0 := by
    have ne := (mem_erase.mp hk).1
    have hu : u j ≠ 0 := by revert j; decide
    simp [formL,ne]
    split <;> simp [hu]
  refine ⟨5 * ∏ k ∈ P, formL i k j, mul_ne_zero (by decide) (prod_ne_zero_iff.mpr nz),?_⟩
  have rem : (∏ k ∈ P, formL i k j * formR i k j) = (∏ k ∈ P, formL i k j)^2 := by
    rw [sq,← prod_mul_distrib]
    exact prod_congr rfl fun k hk => by simp [formL,formR,(mem_erase.mp hk).1]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_assoc,rem]
  have at_i : u j * (formL i i j * formR i i j) = 25 := by
    simpa [formL,formR] using three j
  rw [at_i,mul_pow]
  norm_num

theorem point (f : ℕ → ℕ) (h : pattern g f) (i : Fin g) (j : Fin 4) :
    ∃ y : K, y ≠ 0 ∧ y^2 = (rhs g f (abscissa i j) : K) := by
  obtain ⟨z,hz,he⟩ := all_factors f h i j
  obtain ⟨c,hc,eq⟩ := square_label i j
  rw [eq] at he
  push_cast at he
  have hc' : (c : K) ≠ 0 := by exact_mod_cast hc
  refine ⟨(c:K)*z/3^g,div_ne_zero (mul_ne_zero hc' hz) (pow_ne_zero _ (by norm_num)),?_⟩
  rw [div_pow,mul_pow,← pow_mul,mul_comm g 2,← he]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))

theorem family_points (g l : ℕ) (hl : l.Prime) (hb : 2*g+1 < l) (hg : 1 ≤ g) :
    ∃ f : ℕ → ℕ, (∀ i j, i < j → j < 2*g+1 → f i < f j) ∧
      (∀ i < 2*g+1, ∀ p ∈ places g l, f i ≡ template g l i p [MOD p ^ depth g p]) ∧
      Roots.Sparse (places g l) (2*g+1) f ∧
      (f 0 ≡ f 1 [MOD l] ∧ ¬ f 0 ≡ f 1 [MOD l^2]) ∧ pattern g f ∧
      ∀ (i : Fin g) (j : Fin 4), ∃ y : K, y ≠ 0 ∧ y^2 = (rhs g f (abscissa i j) : K) := by
  obtain ⟨f,hf,ht,hs⟩ := roots g l hl
  have mem : 2 ∈ places g l := mem_insert_of_mem
    (mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩)
  have hp := shape (l := l) (by omega) f (g := g) (fun i hi => ht i hi 2 mem)
  exact ⟨f,hf,ht,hs,marked g l hg hl hb f ht,hp,point f hp⟩

end AllGenusPrimeTwist.Sample
