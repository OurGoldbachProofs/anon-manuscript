import TensorRigidity.MinorPigeonhole
import TensorRigidity.MinorPhi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

open scoped Pointwise
variable {A K : Type*} [CommRing A] [CommRing K] {ι σ β : Type*} [Fintype σ] {k m : ℕ}

theorem pair_sum_left {γ : Type*} [Fintype γ] (f : K →+* A) (B : Matrix σ σ K)
    (c : γ → A) (x : γ → σ → A) (y : σ → A) :
    pair f B (fun a => ∑ i, c i * x i a) y = ∑ i, c i * pair f B (x i) y := by
  simp only [pair, sum_mul, mul_sum]
  rw [sum_comm (f := fun (i : γ) (a : σ) => ∑ b, c i * (f (B a b) * (x i a * y b)))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

theorem pair_sum_right {γ : Type*} [Fintype γ] (f : K →+* A) (B : Matrix σ σ K)
    (c : γ → A) (x : σ → A) (y : γ → σ → A) :
    pair f B x (fun a => ∑ i, c i * y i a) = ∑ i, c i * pair f B x (y i) := by
  simp only [pair, mul_sum]
  rw [sum_comm (f := fun (i : γ) (a : σ) => ∑ b, c i * (f (B a b) * (x a * y i b)))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

theorem pair_v (f : K →+* A) (B : Matrix σ σ K) (X : Matrix ι σ A)
    (hb : ∀ i j, pair f B (X i) (X j) = 0)
    (P Q : Fin (k + 1) → ι) (J : Fin k → σ) :
    pair f B (v X P J) (v X Q J) = 0 := by
  rw [show v X P J = _ from funext (expand X P J), show v X Q J = _ from funext (expand X Q J)]
  rw [pair_sum_left f B (cof X P J) (fun i => X (P i))]
  apply sum_eq_zero
  intro i _
  rw [pair_sum_right f B (cof X Q J) _ (fun j => X (Q j))]
  simp [hb]

theorem pair_map {D : Type*} [CommRing D] (g : A →+* D) (f : K →+* A)
    (B : Matrix σ σ K) (x y : σ → A) :
    pair (g.comp f) B (fun a => g (x a)) (fun a => g (y a)) = g (pair f B x y) := by
  simp only [pair, map_sum, map_mul, RingHom.comp_apply]

theorem fixed_columns (f : K →+* A) (B : β → Matrix σ σ K) (u : σ) (X : Matrix ι σ A)
    (hb : ∀ b i j, pair f (B b) (X i) (X j) = 0)
    (hp : MvPolynomial.X u ^ m ∈ Ideal.span (Set.range (quad ∘ B)))
    (J : Fin k → σ) (S : Fin (m + 1) → Fin (k + 1) → ι) :
    ∏ i, v X (S i) J u ∈ minors X u (k + 1) := by
  let g := Ideal.Quotient.mk (minors X u (k + 1))
  let w := fun P a => g (v X P J a)
  have hs : ∀ P Q a b, w (S 0) u * (w P a * w Q b) = w (S 0) u * (w P b * w Q a) := by
    intro P Q a b
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (swap_mod X u (S 0) P Q J a b)
    rw [map_mul, map_sub, map_mul, map_mul, mul_sub, sub_eq_zero] at h
    exact h
  have hw : ∀ b P Q, pair (g.comp f) (B b) (w P) (w Q) = 0 := by
    intro b P Q
    unfold w
    rw [pair_map, pair_v f _ _ (hb b), map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_prod, Fin.prod_univ_succ]
  exact marked_product (g.comp f) w _ hs B hw u hp (S 0) (fun i => S i.succ)

/-- Step from the size-`k+1` minors to the size-`k+2` minors. -/
theorem raise_minors (f : K →+* A) (B : β → Matrix σ σ K) (u : σ) (X : Matrix ι σ A)
    (hb : ∀ b i j, pair f (B b) (X i) (X j) = 0)
    (hp : MvPolynomial.X u ^ m ∈ Ideal.span (Set.range (quad ∘ B))) (k : ℕ) :
    minors X u k ^ (1 + m * (Fintype.card σ - 1).choose k) ≤ minors X u (k + 1) :=
  powers_of_minors X u _ (fixed_columns f B u X hb hp)

/-- `s` is the number of columns, `k` the number of steps. -/
def exponent (m s k : ℕ) : ℕ := ∏ i ∈ range k, (1 + m * (s - 1).choose i)

theorem iterate_minors (f : K →+* A) (B : β → Matrix σ σ K) (u : σ) (X : Matrix ι σ A)
    (hb : ∀ b i j, pair f (B b) (X i) (X j) = 0)
    (hp : MvPolynomial.X u ^ m ∈ Ideal.span (Set.range (quad ∘ B))) (k : ℕ) :
    minors X u 0 ^ exponent m (Fintype.card σ) k ≤ minors X u k := by
  unfold exponent
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_mul]
    exact (pow_le_pow_left' ih _).trans (raise_minors f B u X hb hp k)

end TensorRigidity.Minor
