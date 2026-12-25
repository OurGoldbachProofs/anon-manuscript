import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

open MvPolynomial
variable {K A : Type*} [CommRing K] [CommRing A] {τ σ : Type*}

/-- Assign successive letters to successive rows, without symmetrization. -/
def place (w : τ → σ → A) (s : ℕ → τ) : List σ → A
  | [] => 1
  | a :: l => w (s 0) a * place w (fun i => s (i + 1)) l

theorem place_perm (w : τ → σ → A) (δ : A)
    (hs : ∀ t t' a b, δ * (w t a * w t' b) = δ * (w t b * w t' a))
    (s : ℕ → τ) {l l' : List σ} (hp : l.Perm l') :
    δ * place w s l = δ * place w s l' := by
  induction hp generalizing s with
  | nil => rfl
  | cons x _ ih =>
    simp only [place]
    rw [mul_left_comm, ih, mul_left_comm]
  | swap x y l =>
    simp only [place]
    rw [← mul_assoc (w _ y), ← mul_assoc (w _ x), ← mul_assoc, hs, mul_assoc]
  | trans _ _ h1 h2 => exact (h1 s).trans (h2 s)

/-- The marked functional. The swap law makes the representative irrelevant. -/
def phi (f : K →+* A) (w : τ → σ → A) (δ : A) (s : ℕ → τ) : MvPolynomial σ K →+ A :=
  AddMonoidHom.mk' (fun p : MvPolynomial σ K =>
    p.coeff.sum fun e c => f c * (δ * place w s e.toMultiset.toList)) (by
      intro p q
      change (p.coeff + q.coeff).sum _ = _
      apply Finsupp.sum_add_index'
      · simp
      · intro a b c
        rw [map_add, add_mul])

theorem phi_monomial (f : K →+* A) (w : τ → σ → A) (δ : A)
    (hs : ∀ t t' a b, δ * (w t a * w t' b) = δ * (w t b * w t' a))
    (s : ℕ → τ) (e : σ →₀ ℕ) (c : K) (l : List σ) (hl : (l : Multiset σ) = e.toMultiset) :
    phi f w δ s (monomial e c) = f c * (δ * place w s l) := by
  change (monomial e c).coeff.sum (fun d r => f r * (δ * place w s d.toMultiset.toList)) = _
  rw [sum_monomial_eq (by simp)]
  congr 1
  exact place_perm w δ hs s (Multiset.coe_eq_coe.mp (by rw [hl, Multiset.coe_toList]))

theorem phi_term (f : K →+* A) (w : τ → σ → A) (δ : A)
    (hs : ∀ t t' a b, δ * (w t a * w t' b) = δ * (w t b * w t' a))
    (s : ℕ → τ) (a b : σ) (r c : K) (e : σ →₀ ℕ) :
    phi f w δ s (C r * X a * X b * monomial e c) =
    f r * (w (s 0) a * w (s 1) b) *
      (f c * (δ * place w (fun i => s (i + 1 + 1)) e.toMultiset.toList)) := by
  have h : C r * X a * X b * monomial e c =
      monomial (Finsupp.single a 1 + (Finsupp.single b 1 + e)) (r * c) := by
    rw [mul_assoc, mul_comm (X b), ← pow_one (X b), ← monomial_add_single, mul_assoc,
      mul_comm (X a), ← pow_one (X a), ← monomial_add_single, C_mul_monomial,
      add_comm e, add_comm _ (Finsupp.single a 1)]
  have hl : ((a :: b :: e.toMultiset.toList : List σ) : Multiset σ) =
      (Finsupp.single a 1 + (Finsupp.single b 1 + e)).toMultiset := by
    change a ::ₘ b ::ₘ (e.toMultiset.toList : Multiset σ) = _
    simp only [Multiset.coe_toList, Finsupp.toMultiset_add, Finsupp.toMultiset_single,
      one_smul, Multiset.singleton_add]
  rw [h, phi_monomial f w δ hs _ _ _ _ hl, place, place, map_mul]
  ring

/-- Pairing over the target ring with coefficients transported from `K`. -/
def pair [Fintype σ] (f : K →+* A) (B : Matrix σ σ K) (x y : σ → A) : A :=
  ∑ a, ∑ b, f (B a b) * (x a * y b)

def quad [Fintype σ] (B : Matrix σ σ K) : MvPolynomial σ K :=
  ∑ a, ∑ b, C (B a b) * X a * X b

theorem phi_quad [Fintype σ] (f : K →+* A) (w : τ → σ → A) (δ : A)
    (hs : ∀ t t' a b, δ * (w t a * w t' b) = δ * (w t b * w t' a))
    (s : ℕ → τ) (B : Matrix σ σ K)
    (hb : pair f B (w (s 0)) (w (s 1)) = 0) (p : MvPolynomial σ K) :
    phi f w δ s (quad B * p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial e c =>
    simp only [quad, sum_mul, map_sum, phi_term f w δ hs]
    simp only [← sum_mul]
    exact mul_eq_zero_of_left hb _

theorem phi_span [Fintype σ] {β : Type*} (f : K →+* A) (w : τ → σ → A) (δ : A)
    (hs : ∀ t t' a b, δ * (w t a * w t' b) = δ * (w t b * w t' a))
    (s : ℕ → τ) (B : β → Matrix σ σ K) (hb : ∀ i t t', pair f (B i) (w t) (w t') = 0)
    {p : MvPolynomial σ K} (hp : p ∈ Ideal.span (Set.range (quad ∘ B))) :
    phi f w δ s p = 0 := by
  suffices ∀ q, phi f w δ s (p * q) = 0 by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i, rfl⟩ := h
    exact phi_quad f w δ hs s (B i) (hb i _ _)
  | zero => simp
  | add x y _ _ hx hy =>
    intro q
    rw [add_mul, map_add, hx, hy, add_zero]
  | smul a x _ ih =>
    intro q
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    apply ih

theorem place_replicate (w : τ → σ → A) (P : τ) (u : σ) {m : ℕ} (s : Fin m → τ) :
    place w (fun i => (List.ofFn s).getD i P) (List.replicate m u) =
      ∏ i, w (s i) u := by
  induction m with
  | zero => simp [place]
  | succ m ih =>
    rw [List.ofFn_succ, List.replicate_succ, place, Fin.prod_univ_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih (fun i => s i.succ)]

/-- No factorial, degree bound on cofactors or nonvanishing scalar is needed. -/
theorem marked_product [Fintype σ] {β : Type*} (f : K →+* A) (w : τ → σ → A) (δ : A)
    (hs : ∀ t t' a b, δ * (w t a * w t' b) = δ * (w t b * w t' a))
    (B : β → Matrix σ σ K) (hb : ∀ i t t', pair f (B i) (w t) (w t') = 0)
    (u : σ) {m : ℕ} (hp : X u ^ m ∈ Ideal.span (Set.range (quad ∘ B)))
    (P : τ) (s : Fin m → τ) :
    δ * ∏ i, w (s i) u = 0 := by
  have h := phi_span f w δ hs (fun i => (List.ofFn s).getD i P) B hb hp
  rw [X_pow_eq_monomial, phi_monomial f w δ hs _ _ _ (List.replicate m u)
    (by rw [Multiset.coe_replicate, Finsupp.toMultiset_single, Multiset.nsmul_singleton]),
    map_one, one_mul, place_replicate] at h
  exact h

end TensorRigidity.Minor
