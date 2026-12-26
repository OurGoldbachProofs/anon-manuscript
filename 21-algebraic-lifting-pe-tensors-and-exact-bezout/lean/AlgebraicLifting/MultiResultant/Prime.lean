import AlgebraicLifting.MultiResultant.Resultant

/-! The affine incidence parametrization has one parameter fewer than the
coefficient space. This also treats empty products and zero-dimensional factors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open scoped Classical

theorem variable_count {A B : Type} [Fintype A] [Fintype B]
    (φ : MvPolynomial A ℤ →+* MvPolynomial B ℤ) (h : Function.Injective φ) :
    Fintype.card A ≤ Fintype.card B := by
  let ψ : MvPolynomial A ℤ →ₐ[ℤ] MvPolynomial B ℤ :=
    { φ with commutes' := by intro i; simp }
  have ht := (algebraicIndependent_X A ℤ).map' (f := ψ) h
  have hc := ht.cardinalMk_le_trdeg.trans
    (IsTranscendenceBasis.mvPolynomial B ℤ).cardinalMk_eq_trdeg.ge
  simpa only [Cardinal.mk_fintype, Nat.cast_le] using hc

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

/-- The eliminated variables do not occur on the right hand side of the substitution. -/
theorem solve_congr {R : Type} [CommRing R] {k : ∀ i, Slot τ d i} {c c' : Index τ d → R}
    {x : β ⊕ ι → R} (h : ∀ i e, e ≠ k i → c ⟨i,e⟩ = c' ⟨i,e⟩) :
    solve k c x = solve k c' x := by
  funext a
  obtain ⟨i,e⟩ := a
  simp only [solve]
  split
  · congr 1
    exact sum_congr rfl fun j hj => congrArg (· * term i j x) (h i j (mem_erase.mp hj).1)
  exact h _ _ ‹_›

abbrev Free (τ : ι → β) (d : Option ι → β → ℕ) :=
  {a : Index τ d // a.2 ≠ initial τ d a.1}

theorem free_count (τ : ι → β) (d : Option ι → β → ℕ) :
    Fintype.card (Free τ d ⊕ ι) + 1 = Fintype.card (Index τ d) := by
  let P (a : Index τ d) := a.2 = initial τ d a.1
  let e : Option ι ≃ {a : Index τ d // P a} :=
    { toFun := fun i => ⟨key τ d i,rfl⟩
      invFun := fun a => a.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i,s⟩,hs⟩
        change s = initial τ d i at hs
        subst s
        rfl }
  have h := Fintype.card_subtype_le P
  rw [Fintype.card_sum,show Fintype.card (Free τ d) = _ from Fintype.card_subtype_compl P,
    ← Fintype.card_congr e,Fintype.card_option]
  rw [← Fintype.card_congr e,Fintype.card_option] at h
  omega

theorem incidence_noninjective (τ : ι → β) (d : Option ι → β → ℕ) :
    ¬ Function.Injective (incidence τ d) := by
  let T := MvPolynomial (Free τ d ⊕ ι) ℤ
  let c (a : Index τ d) : T :=
    if h : a.2 ≠ initial τ d a.1 then X (.inl ⟨a,h⟩) else 0
  let x : β ⊕ ι → T := Sum.elim (fun _ => 1) (X ∘ Sum.inr)
  let v := solve (initial τ d) c x
  let f : Free τ d ⊕ ι → Index τ d ⊕ ι := Sum.map Subtype.val id
  let φ : T →+* Parameters τ d := (rename f).toRingHom
  have he : φ ∘ x = chart τ d := by
    funext a
    cases a with
    | inl _ => exact map_one φ
    | inr j => exact rename_X f (.inr j)
  have hv : φ ∘ v = generic τ d := by
    unfold v generic
    rw [map_solve,he]
    apply solve_congr
    intro i a ha
    change φ (c ⟨i,a⟩) = _
    rw [show c ⟨i,a⟩ = X (.inl ⟨⟨i,a⟩,ha⟩) from dite_eq_left ha]
    exact rename_X f (.inl ⟨⟨i,a⟩,ha⟩)
  have hf : φ ∘ spec v = incidence τ d := by
    funext p
    rw [Function.comp_apply,map_spec,hv,incidence]
  intro h
  rw [← hf] at h
  have hc := variable_count (spec v) (Function.Injective.of_comp h)
  have hn := free_count τ d
  omega

theorem resultant_prime (hd : Meets τ d) : Prime (resultant τ d hd) := by
  refine ⟨?_,?_,fun a b => ?_⟩
  · intro h
    apply incidence_noninjective τ d
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [resultant_dvd hd,h,zero_dvd_iff] at hp
    exact hp
  · intro h
    exact (h.map (incidence τ d)).ne_zero (incidence_resultant _)
  simp only [← resultant_dvd,map_mul,mul_eq_zero,imp_self]

end AlgebraicLifting.MultiResultant
