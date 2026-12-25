import AlgebraicLifting.Intersection.GradedAuxiliary

/-! # Cancelling a common monomial in the simplex direction -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MvPolynomial MixedVolume Finset

variable {ι K : Type} [Fintype ι] [Field K] [DecidableEq ι]
    (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K)

abbrev W := piece (wide P) K
abbrev J := relations (wide P) some f

def Carries (b : Option ι →₀ ℕ) (q : MvPolynomial ι K) (k : ℕ) : Prop :=
  ∀ n ≥ b, ∀ p ∈ W P (K := K) n, q*p ∈ W P (n + extra ι k) ∧
    (q*p ∈ J P f (n + extra ι k) ↔ p ∈ J P f n)

variable {P f} {b : Option ι →₀ ℕ}

theorem carries_one : Carries P f b 1 0 := by
  intro n _ p hp
  simp [extra,hp]

theorem Carries.mul {q r : MvPolynomial ι K} {k l : ℕ}
    (hq : Carries P f b q k) (hr : Carries P f b r l) : Carries P f b (q*r) (l+k) := by
  intro n hn p hp
  obtain ⟨hrp,he⟩ := hr n hn p hp
  obtain ⟨hqp,he'⟩ := hq _ (hn.trans le_self_add) _ hrp
  rw [mul_assoc, show extra ι (l+k) = extra ι l + extra ι k from Finsupp.single_add _ _ _, ← add_assoc]
  exact ⟨hqp, he'.trans he⟩

theorem Carries.pow {q : MvPolynomial ι K} {k : ℕ} (hq : Carries P f b q k) (m : ℕ) :
    Carries P f b (q^m) (m*k) := by
  induction m with
  | zero => rw [pow_zero, zero_mul]; exact carries_one
  | succ m ih =>
    rw [pow_succ', Nat.succ_mul]
    exact hq.mul ih

theorem Carries.prod (h : ∀ i, Carries P f b (X i) 1) (s : Finset ι) :
    Carries P f b (∏ i ∈ s, X i) s.card := by
  induction s using Finset.induction_on with
  | empty => rw [card_empty, prod_empty]; exact carries_one
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    exact (h i).mul ih

theorem transport [IsAlgClosed K] (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hc : BernsteinCondition P f) :
    ∃ b, Carries P f b 1 1 ∧ ∀ i, Carries P f b (X i) 1 := by
  obtain ⟨b,hb⟩ := vertex_injective (P := wide P) (e := some) (f := f) hs hc
  have h (v : (wide P none).verts) : Carries P f b (atom K v.val) 1 := by
    intro n hn p hp
    have hm : atom K v.val ∈ MixedVolume.slice K (wide P none).body :=
      atom_mem K (hull_mem v.property)
    exact ⟨push_in_piece (wide P) (j := none) hm hp, hb _ v n hn p hp,
      push_relation (wide P) some f (j := none) hm n p⟩
  refine ⟨b,?_,fun i => ?_⟩
  · simpa [atom_formula] using h ⟨0, mem_insert_self _ _⟩
  · have hv : Pi.single i 1 ∈ (wide P none).verts :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    have he : atom K (Pi.single i 1) = (X i : MvPolynomial ι K) := by
      rw [atom_formula, prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    rw [← he]
    exact h ⟨_,hv⟩

theorem cancel_transport (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (h1 : Carries P f b 1 1) (hx : ∀ i, Carries P f b (X i) 1)
    (n : Option ι →₀ ℕ) (hn : b ≤ n) {p : MvPolynomial ι K} (hp : p ∈ W P n)
    (m k : ℕ) (he : (∏ i, X i)^m * p ∈ J P f (n + extra ι k)) :
    p ∈ J P f n := by
  let r := m * (univ : Finset ι).card
  have h (a : ℕ) : Carries P f b 1 a := by simpa using h1.pow a
  obtain ⟨hp',he'⟩ := h k n hn p hp
  rw [one_mul] at hp' he'
  apply he'.mp
  apply (((Carries.prod hx univ).pow m) _ (hn.trans le_self_add) _ hp').2.mp
  have hh : (1 : MvPolynomial ι K) * ((∏ i, X i)^m * p) ∈ J P f (n + extra ι k + extra ι r) :=
    ((h r _ (hn.trans le_self_add) _ (relations_le (P := wide P) (e := some)
      (f := f) hs _ he)).2.mpr he)
  rwa [one_mul] at hh

end AlgebraicLifting.Intersection.Graded
