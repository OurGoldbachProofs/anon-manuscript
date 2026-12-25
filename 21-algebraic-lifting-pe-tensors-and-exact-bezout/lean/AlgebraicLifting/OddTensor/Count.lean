import AlgebraicLifting.OddTensor.Fiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.OddTensor

open Matrix MvPolynomial
variable {A B K S : Type} [Field K] [Fintype A] [DecidableEq A] [Fintype S]
    {D m p r : ℕ} [CharP K p]

theorem rowBound [Fintype B] (M : Matrix A B (MvPolynomial A K))
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hm : p ∣ m) (hp : 0 < m)
    (s : Finset A) (c : S → ↥s → B) (V : Finset K)
    (t : S → A → K) (ht : Function.Injective t) (hv : ∀ a i, t a i ∈ V)
    (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m)
    (hn : ∀ a, ((atPoint M (t a)).transpose.submatrix (c a) Subtype.val).det ≠ 0)
    (he : ∀ a, Submodule.span K (Set.range ((atPoint M (t a)).col ∘ c a)) =
      Submodule.span K (Set.range (atPoint M (t a)).col)) :
    Fintype.card S ≤ ((Fintype.card B).choose s.card * V.card ^ s.card) *
      (1 + m * (s.card * D)) ^ (Fintype.card A - s.card) := by
  classical
  let L := (Finset.univ : Finset B).powersetCard s.card
  have inj (a) : Function.Injective (c a) := by
    intro i j h
    apply (linearIndependent_rows_of_det_ne_zero (hn a)).injective
    funext k
    simp [Matrix.row, h]
  let cols (a) : ↥L := ⟨Finset.univ.image (c a), Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ (inj a)]; simp⟩⟩
  let key : S → ↥L × (↥s → ↥V) := fun a => (cols a, fun i => ⟨t a i.val, hv a _⟩)
  rw [show (Fintype.card B).choose s.card * V.card ^ s.card =
      Fintype.card (↥L × (↥s → ↥V)) by simp [L]]
  apply countBy key
  rintro ⟨u, w⟩
  let e : ↥s ≃ ↥u.val := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp u.property).2.symm)
  let v : ↥s → B := fun i => (e i).val
  have hc (a : {a // key a = (u, w)}) : ∃ ρ : Equiv.Perm ↥s, v = c a.val ∘ ρ := by
    have h : Finset.univ.image (c a.val) = u.val :=
      congrArg (fun z => z.1.val) a.property
    have hv' (i) : ∃ j, c a.val j = v i := by
      have hmem : v i ∈ Finset.univ.image (c a.val) := h.symm ▸ (e i).property
      simpa using hmem
    choose f hf using hv'
    have hi : Function.Injective f := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      exact (hf i).symm.trans ((congrArg (c a.val) hij).trans (hf j))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
      funext fun i => (hf i).symm⟩
  refine fixedChart M hD hm hp s v (fun i => (w i).val)
    (t ∘ Subtype.val) (ht.comp Subtype.val_injective) ?_ (fun a => hl _) ?_ ?_
  · intro a i
    exact congrArg (fun z => (z.2 i).val) a.property
  · intro a
    obtain ⟨ρ, hρ⟩ := hc a
    rw [hρ, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
    exact (linearIndependent_rows_of_det_ne_zero (hn a.val)).comp ρ ρ.injective
  · intro a
    obtain ⟨ρ, hρ⟩ := hc a
    rw [hρ, ← Function.comp_assoc, Set.range_comp, ρ.surjective.range_eq, Set.image_univ]
    exact he _

def cost (n b q m D r : ℕ) :=
  n.choose r * ((b.choose r * q ^ r) * (1 + m * (r * D)) ^ (n-r))

theorem exactRank [Fintype B] (M : Matrix A B (MvPolynomial A K))
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hm : p ∣ m) (hp : 0 < m)
    (V : Finset K) (t : S → A → K) (ht : Function.Injective t)
    (hv : ∀ a i, t a i ∈ V) (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m)
    (hr : ∀ a, (atPoint M (t a)).rank = r) :
    Fintype.card S ≤ cost (Fintype.card A) (Fintype.card B) V.card m D r := by
  classical
  let L := (Finset.univ : Finset A).powersetCard r
  have witness (a : S) : ∃ (s : ↥L) (c : ↥s.val → B),
      ((atPoint M (t a)).transpose.submatrix c Subtype.val).det ≠ 0 ∧
      Submodule.span K (Set.range ((atPoint M (t a)).col ∘ c)) =
        Submodule.span K (Set.range (atPoint M (t a)).col) := by
    obtain ⟨s, c, hs, h, e⟩ := chooseMinor (atPoint M (t a))
    exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs.trans (hr a)⟩⟩, c, h, e⟩
  choose s c hn he using witness
  unfold cost
  rw [show (Fintype.card A).choose r = Fintype.card ↥L by simp [L]]
  apply countBy s
  intro u
  have hu : u.val.card = r := (Finset.mem_powersetCard.mp u.property).2
  have get (a : {a // s a = u}) : ∃ v : ↥u.val → B,
      ((atPoint M (t a.val)).transpose.submatrix v Subtype.val).det ≠ 0 ∧
      Submodule.span K (Set.range ((atPoint M (t a.val)).col ∘ v)) =
        Submodule.span K (Set.range (atPoint M (t a.val)).col) := by
    rcases a with ⟨a, rfl⟩
    exact ⟨c a, hn a, he a⟩
  choose v h1 h2 using get
  have h := rowBound M hD hm hp u.val v V (t ∘ Subtype.val) (ht.comp Subtype.val_injective)
    (fun a => hv _) (fun a => hl _) h1 h2
  rw [hu] at h
  exact h

theorem rankBound [Fintype B] (M : Matrix A B (MvPolynomial A K))
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hm : p ∣ m) (hp : 0 < m)
    (V : Finset K) (t : S → A → K) (ht : Function.Injective t)
    (hv : ∀ a i, t a i ∈ V) (hl : ∀ a, DiagLaw (atPoint M (t a)) (t a) m)
    (hr : ∀ a, (atPoint M (t a)).rank ≤ r) :
    Fintype.card S ≤ ∑ i : Fin (r+1), cost (Fintype.card A) (Fintype.card B) V.card m D i := by
  classical
  let f : S → Fin (r+1) := fun a => ⟨_, Nat.lt_succ_of_le (hr a)⟩
  have h := Fintype.sum_fiberwise f (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  refine Finset.sum_le_sum fun i _ => exactRank M hD hm hp V (t ∘ Subtype.val)
    (ht.comp Subtype.val_injective) (fun a => hv _) (fun a => hl _) ?_
  intro a
  exact congrArg Fin.val a.property

variable {d : ℕ}

theorem tensorBound (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hD : ∀ a, (T a).totalDegree ≤ D) (hd : p ∣ d+1)
    (hdiag : ∀ i, T (fun _ => i) = X i)
    (hc : ∀ y : A → K, ∀ x, evalDiag (eval y ∘ T) x =
      ∑ i, (eval y ∘ T) (fun _ => i) * x i ^ (d+1))
    (V : Finset K) (t : S → A → K) (ht : Function.Injective t)
    (hv : ∀ a i, t a i ∈ V) (hr : ∀ a, (flat (eval (t a) ∘ T)).rank ≤ r) :
    Fintype.card S ≤ ∑ i : Fin (r+1),
      cost (Fintype.card A) (Fintype.card A ^ d) V.card (d+1) D i := by
  let M : Matrix A (Fin d → A) (MvPolynomial A K) := Matrix.of fun i b => T (Fin.cons i b)
  have h := rankBound M (D := D) (fun i b => hD (Fin.cons i b)) hd (Nat.succ_pos d)
    V t ht hv (fun a => flattenLaw (eval (t a) ∘ T) (t a)
      (by intro x; simpa only [Function.comp_apply, hdiag, eval_X] using hc (t a) x)) hr
  simpa [Fintype.card_fun] using h

variable [Fact p.Prime]

theorem cyclicRank (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hD : ∀ a, (T a).totalDegree ≤ D) {e : ℕ} (hd : d+1 = p ^ (e+1))
    (hdiag : ∀ i, T (fun _ => i) = X i) (hc : ∀ a, T (shift a) = T a)
    (V : Finset K) (t : S → A → K) (ht : Function.Injective t)
    (hv : ∀ a i, t a i ∈ V) (hr : ∀ a, (flat (eval (t a) ∘ T)).rank ≤ r) :
    Fintype.card S ≤ ∑ i : Fin (r+1),
      cost (Fintype.card A) (Fintype.card A ^ d) V.card (d+1) D i :=
  tensorBound T hD (hd.symm ▸ dvd_pow_self p (Nat.succ_ne_zero e)) hdiag
    (fun y => cyclicPowerDiag hd _ (fun a => congrArg (eval y) (hc a))) V t ht hv hr

theorem symmetricRank (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hD : ∀ a, (T a).totalDegree ≤ D) {e : ℕ} (hd : d+1 = p ^ (e+1))
    (hdiag : ∀ i, T (fun _ => i) = X i)
    (hc : ∀ a (u : Equiv.Perm (Fin (d+1))), T (a ∘ u) = T a)
    (V : Finset K) (t : S → A → K) (ht : Function.Injective t)
    (hv : ∀ a i, t a i ∈ V) (hr : ∀ a, (flat (eval (t a) ∘ T)).rank ≤ r) :
    Fintype.card S ≤ ∑ i : Fin (r+1),
      cost (Fintype.card A) (Fintype.card A ^ d) V.card (d+1) D i :=
  cyclicRank T hD hd hdiag (fun a => hc a (Equiv.addRight 1)) V t ht hv hr

end AlgebraicLifting.OddTensor
