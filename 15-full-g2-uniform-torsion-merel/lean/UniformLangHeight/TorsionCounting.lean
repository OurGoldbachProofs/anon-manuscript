import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.TorsionCounting

/-- A principal quotient of a lower-dimensional component has bounded
kernel. The index of that component is also bounded. -/
def ComponentStep (N C E T : ℕ) : Prop :=
  ∃ B I : ℕ, B ≤ E*T ∧ I ≤ C ∧ N ≤ I*B

theorem componentCount {N C E T : ℕ} (h : ComponentStep N C E T) : N ≤ C*(E*T) := by
  obtain ⟨B,I,hb,hi,hn⟩ := h
  exact hn.trans (Nat.mul_le_mul hi hb)

def cap (C E L : ℕ) (u : ℕ → ℕ) (g : ℕ) : ℕ :=
  max L (C * (E * (Finset.range g).sup u))


/-- The smaller dimensions can use a larger field bound. Membership
means that the given integer occurs as a group order. -/
def Recurrence (N : ℕ → ℕ → ℕ → Prop) (C E L ext : ℕ → ℕ → ℕ) : Prop :=
  ∀ g d n, N g d n → n ≤ L g d ∨ ∃ j < g, ∃ t,
    N j (ext g d) t ∧ ComponentStep n (C g d) (E g d) t

theorem byDimension {N : ℕ → ℕ → ℕ → Prop} {C E L ext B : ℕ → ℕ → ℕ}
    (step : Recurrence N C E L ext)
    (hb : ∀ g d, cap (C g d) (E g d) (L g d) (fun j => B j (ext g d)) g ≤ B g d)
    (g d n : ℕ) (hn : N g d n) : n ≤ B g d := by
  induction g using Nat.strong_induction_on generalizing d n with
  | ind g ih =>
    apply le_trans _ (hb g d)
    unfold cap
    rcases step g d n hn with h | ⟨j,hj,t,ht,hs⟩
    · exact le_max_of_le_left h
    apply le_max_of_le_right
    refine (componentCount hs).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    exact (ih j hj _ _ ht).trans (Finset.le_sup (f := fun k => B k (ext g d)) (Finset.mem_range.mpr hj))

theorem quotientFibers {A B : Type*} [DecidableEq B] (T : Finset A) (f : A → B)
    {m b : ℕ} (hs : (T.image f).card ≤ b)
    (hf : ∀ y ∈ T.image f, (T.filter fun x => f x = y).card ≤ m) :
    T.card ≤ m*b :=
  (T.card_le_mul_card_image m hf).trans (Nat.mul_le_mul_left _ hs)

/-- A high-level moduli point count, with the field kept fixed. -/
def LevelCount (u : ℕ → ℕ → ℕ → ℕ) (g N d n : ℕ) : Prop := n ≤ u g N d

/-- The integral slice gives this many polarized classes, up to
the automorphism factor of a positive definite lattice. -/
def SliceEstimate (order mass classes : ℕ) : Prop := order ≤ mass*classes

theorem sylowBound {u : ℕ → ℕ → ℕ → ℕ} {g N d n m r : ℕ}
    (hs : SliceEstimate r m n) (hu : LevelCount u g N d n) :
    r ≤ m*u g N d := hs.trans (Nat.mul_le_mul_left _ hu)


theorem lcmBound {t M : ℕ}
    (h : ∀ p k : ℕ, p.Prime → p^k ∣ t → p^k ≤ M) :
    t ∣ (Finset.Icc 1 M).lcm id := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  exact Finset.dvd_lcm (f := id) (b := p^k)
    (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero),h p k hp hd⟩)

end UniformLangHeight.TorsionCounting

#print axioms UniformLangHeight.TorsionCounting.componentCount
#print axioms UniformLangHeight.TorsionCounting.byDimension
#print axioms UniformLangHeight.TorsionCounting.quotientFibers
#print axioms UniformLangHeight.TorsionCounting.sylowBound
#print axioms UniformLangHeight.TorsionCounting.lcmBound
