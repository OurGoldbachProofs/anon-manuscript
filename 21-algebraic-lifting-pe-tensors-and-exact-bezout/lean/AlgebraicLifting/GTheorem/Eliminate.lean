import AlgebraicLifting.GTheorem.Reduction

/-! Differentiate each parameter once in the quotient by their squares. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

def word (w : Multiset σ) : Poly σ K := (w.map X).prod

theorem word_add (v w : Multiset σ) :
    word (K := K) (v+w) = word v * word w := by simp [word]

theorem word_cons (i : σ) (w : Multiset σ) :
    word (K := K) (i ::ₘ w) = X i * word w := by simp [word]

theorem word_val (w : Finset σ) : word (K := K) w.val = ∏ i ∈ w, X i := rfl

def IndependentRows (A : ι → Poly σ K) : Prop :=
  ∀ i j, ∃ D : Diff K, coeffD D (A i) = X j ∧ ∀ k, k ≠ i → coeffD D (A k) = 0

theorem coeffD_one (D : Diff K) : coeffD D (1 : Poly σ K) = 0 := by
  have h := coeffD_mul D (1 : Poly σ K) 1
  rw [mul_one,mul_one,one_mul] at h
  exact left_eq_add.mp h

theorem coeffD_prod (D : Diff K) {A : ι → Poly σ K} {s : Finset ι}
    (h : ∀ i ∈ s, coeffD D (A i) = 0) : coeffD D (∏ i ∈ s, A i) = 0 :=
  prod_induction A (fun p => coeffD D p = 0) (fun p q hp hq => by
    rw [coeffD_mul,hp,hq,mul_zero,zero_mul,zero_add]) (coeffD_one D) h

theorem coeffD_X (D : Diff K) (j : σ) : coeffD D (X j) = 0 := by
  have h : D.toAddMonoidHom 1 = 0 := by
    have e := D.rule 1 1
    rw [mul_one,one_mul,mul_one] at e
    exact left_eq_add.mp e
  change coeffD D (monomial (Finsupp.single j 1) 1) = 0
  rw [coeffD_mono,h,map_zero]

variable [CharP K 2] [Fintype ι] {F : T → Finset σ} {μ : ι → Poly σ K}

theorem eliminate {κ : Type} {A : κ → Poly σ K} (ha : IndependentRows A)
    (s : Finset κ) (v : Poly σ K) (hv : ∀ D, coeffD D v = 0)
    (h : (∏ i ∈ s, A i) * v ∈ thick F μ)
    (w : Multiset σ) (hw : s.card ≤ w.card) : word w * v ∈ thick F μ := by
  induction s using Finset.induction_on generalizing v w with
  | empty =>
    rw [prod_empty,one_mul] at h
    exact Ideal.mul_mem_left _ _ h
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hw
    obtain ⟨j,hj⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < w.card)
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hj
    obtain ⟨D,hd,hz⟩ := ha i j
    rw [prod_insert hi] at h
    have e := thick_d D h
    rw [coeffD_mul,hv,mul_zero,add_zero,coeffD_mul,hd,
      coeffD_prod D (fun k hk => hz k (fun he => hi (he ▸ hk))),mul_zero,add_zero,
      mul_comm (X j),mul_assoc] at e
    rw [word_cons,mul_comm (X j),mul_assoc]
    refine ih _ (fun D' => ?_) e u (by rw [Multiset.card_cons] at hw; omega)
    rw [coeffD_mul,hv,coeffD_X,zero_mul,mul_zero,zero_add]


theorem descend {A : Option ι → Poly σ K} (ha : IndependentRows A)
    {p : Poly σ K} {r : ℕ}
    (h : A none ^ r * p^2 ∈ red F (fun i => A (some i)))
    (w : Multiset σ) (hw : Fintype.card ι + r % 2 ≤ 2*w.card) :
    word w * (A none ^ (r/2) * p) ∈ red F (fun i => A (some i)) := by
  let v := A none ^ (r/2) * p
  let J := thick F (fun i => A (some i))
  have hv (D : Diff K) : coeffD D (v^2) = 0 := coeffD_sq _ _
  have e : (∏ i, A (some i)) * (A none ^ (r%2) * v^2) ∈ J := by
    unfold v
    rw [mul_pow,← pow_mul,← mul_assoc (A none ^ _),← pow_add,
      show r%2 + r/2*2 = r by omega]
    exact to_thick h
  have hh : word (w+w) * v^2 ∈ J := by
    rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with hr|hr
    · have hb : IndependentRows (fun i => A (some i)) := by
        intro i j
        obtain ⟨D,hd,hk⟩ := ha (some i) j
        exact ⟨D,hd,fun k hki => hk _ (fun he => hki (Option.some.inj he))⟩
      rw [hr,pow_zero,one_mul] at e
      exact eliminate hb univ _ hv e _ (by rw [card_univ,Multiset.card_add]; omega)
    rw [hr,pow_one,← mul_assoc,mul_comm _ (A none),← Fintype.prod_option] at e
    exact eliminate ha univ _ hv e _ (by
      rw [card_univ,Fintype.card_option,Multiset.card_add]; omega)
  rw [word_add,← sq,← mul_pow] at hh
  exact of_thick hh

end AlgebraicLifting.GTheorem
