import TensorRigidity.MinorFull

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

open MvPolynomial
open scoped Pointwise
variable {K A : Type*} [CommRing K] [CommRing A] {ι σ β : Type*}

/-- A third factor already supplies the marker when all two-minors annihilate
the entries. -/
theorem place_perm_three (w : ι → σ → A)
    (hs : ∀ r c i j a b, w r c * (w i a * w j b) = w r c * (w i b * w j a))
    (s : ℕ → ι) {l l' : List σ} (hp : l.Perm l') (hl : l.length = 3) :
    place w s l = place w s l' := by
  induction hp generalizing s with
  | nil => rfl
  | cons x h _ =>
    simp only [place]
    exact place_perm w _ (hs _ _) _ h
  | swap x y l =>
    cases l with
    | nil => simp at hl
    | cons c l =>
      simp only [place]
      have h := hs (s 2) c (s 0) (s 1) y x
      linear_combination place w (fun i => s (i + 1 + 1 + 1)) l * h
  | trans h _ h1 h2 => exact (h1 s hl).trans (h2 s (h.length_eq.symm.trans hl))

def cubicPhi (f : K →+* A) (w : ι → σ → A) (s : ℕ → ι) : MvPolynomial σ K →+ A :=
  AddMonoidHom.mk' (fun p : MvPolynomial σ K =>
    p.coeff.sum fun e c => f c *
      (if e.toMultiset.card = 3 then place w s e.toMultiset.toList else 0)) (by
      intro p q
      change (p.coeff + q.coeff).sum _ = _
      apply Finsupp.sum_add_index'
      · simp
      · intro a b c
        rw [map_add, add_mul])

theorem cubic_monomial (f : K →+* A) (w : ι → σ → A)
    (hs : ∀ r c i j a b, w r c * (w i a * w j b) = w r c * (w i b * w j a))
    (s : ℕ → ι) (e : σ →₀ ℕ) (c : K) (l : List σ) (hl : (l : Multiset σ) = e.toMultiset) :
    cubicPhi f w s (monomial e c) = f c * (if l.length = 3 then place w s l else 0) := by
  change (monomial e c).coeff.sum (fun d r => f r *
    (if d.toMultiset.card = 3 then place w s d.toMultiset.toList else 0)) = _
  rw [sum_monomial_eq (by simp)]
  have hc := congrArg Multiset.card hl
  rw [Multiset.coe_card] at hc
  rw [← hc]
  split
  · rename_i h
    congr 1
    exact place_perm_three w hs s (Multiset.coe_eq_coe.mp (by rw [hl, Multiset.coe_toList]))
      (by rw [Multiset.length_toList, ← hc, h])
  · rfl

theorem cubic_term (f : K →+* A) (w : ι → σ → A)
    (hs : ∀ r c i j a b, w r c * (w i a * w j b) = w r c * (w i b * w j a))
    (s : ℕ → ι) (a b : σ) (r c : K) (e : σ →₀ ℕ) :
    cubicPhi f w s (C r * X a * X b * monomial e c) =
    f r * (w (s 0) a * w (s 1) b) * (f c *
      (if e.toMultiset.card = 1 then place w (fun i => s (i + 1 + 1)) e.toMultiset.toList
        else 0)) := by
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
  rw [h, cubic_monomial f w hs _ _ _ _ hl, place, place, map_mul]
  simp only [List.length_cons, Multiset.length_toList]
  split_ifs <;> first | omega | ring

theorem cubic_quad [Fintype σ] (f : K →+* A) (w : ι → σ → A)
    (hs : ∀ r c i j a b, w r c * (w i a * w j b) = w r c * (w i b * w j a))
    (s : ℕ → ι) (B : Matrix σ σ K)
    (hb : pair f B (w (s 0)) (w (s 1)) = 0) (p : MvPolynomial σ K) :
    cubicPhi f w s (quad B * p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial e c =>
    simp only [quad, sum_mul, map_sum, cubic_term f w hs]
    simp only [← sum_mul]
    exact mul_eq_zero_of_left hb _

theorem cubic_span [Fintype σ] (f : K →+* A) (w : ι → σ → A)
    (hs : ∀ r c i j a b, w r c * (w i a * w j b) = w r c * (w i b * w j a))
    (s : ℕ → ι) (B : β → Matrix σ σ K) (hb : ∀ i t t', pair f (B i) (w t) (w t') = 0)
    {p : MvPolynomial σ K} (hp : p ∈ Ideal.span (Set.range (quad ∘ B))) :
    cubicPhi f w s p = 0 := by
  suffices ∀ q, cubicPhi f w s (p * q) = 0 by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i, rfl⟩ := h
    exact cubic_quad f w hs s (B i) (hb i _ _)
  | zero => simp
  | add x y _ _ hx hy =>
    intro q
    rw [add_mul, map_add, hx, hy, add_zero]
  | smul a x _ ih =>
    intro q
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    apply ih

theorem cubic_product [Fintype σ] (f : K →+* A) (w : ι → σ → A)
    (hs : ∀ r c i j a b, w r c * (w i a * w j b) = w r c * (w i b * w j a))
    (B : β → Matrix σ σ K) (hb : ∀ i t t', pair f (B i) (w t) (w t') = 0)
    (u : σ) (hp : X u ^ 3 ∈ Ideal.span (Set.range (quad ∘ B))) (i j l : ι) :
    w i u * w j u * w l u = 0 := by
  let s : ℕ → ι := fun t => if t = 0 then i else if t = 1 then j else l
  have h := cubic_span f w hs s B hb hp
  rw [X_pow_eq_monomial, cubic_monomial f w hs _ _ _ (List.replicate 3 u)
    (by rw [Multiset.coe_replicate, Finsupp.toMultiset_single, Multiset.nsmul_singleton])] at h
  simpa [s, List.replicate_succ, place, mul_assoc] using h

theorem binary_cube {F : Type*} [Field F] [Fintype σ] [Fintype β]
    (f : F →+* A) (B : β → Matrix σ σ F)
    (hB : ∀ x, (∀ b, B b *ᵥ x = 0) → x = 0)
    (u : σ) (Y : Matrix ι σ A) (hb : ∀ b i j, pair f (B b) (Y i) (Y j) = 0)
    (hp : X u ^ 3 ∈ Ideal.span (Set.range (quad ∘ B))) (hs : Fintype.card σ = 2) :
    Ideal.span (Set.range (fun i => Y i u)) ^ 3 = ⊥ := by
  have hw : ∀ r c i j a b, Y r c * (Y i a * Y j b) = Y r c * (Y i b * Y j a) := by
    intro r c i j a b
    let P : Fin 2 → ι := ![i,j]
    let J : Fin 1 → σ := fun _ => b
    have h := congrFun (full_row f B hB a Y hb P J hs r) c
    rw [v, Matrix.det_fin_two] at h
    simp [P, J] at h
    linear_combination h
  rw [pow_succ, pow_two, Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_eq_bot]
  intro x hx
  obtain ⟨y, hy, _, ⟨l, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hy
  exact cubic_product f Y hw B hb u hp i j l

end TensorRigidity.Minor
