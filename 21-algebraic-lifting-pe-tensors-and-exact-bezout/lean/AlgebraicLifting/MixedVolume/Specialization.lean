import AlgebraicLifting.MixedVolume.Annihilator

/-! # Specialization of a multivariate polynomial kernel

A coefficient vector indexed by m contributes to the exponent m for
the fixed term and to m + eᵥ for vertex v. We protect all these exponents
at once, so specialization commutes with testing the row relation. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial Finset

variable {V ι K : Type} [Field K] [Fintype V] [DecidableEq V]

def advance (m : V → ℕ) (a : Option V) : V → ℕ :=
  a.elim m (fun v => m + Pi.single v 1)

theorem code_advance (m b : V → ℕ) (a : Option V) :
    code b (advance m a) = code b m + rowPower b a := by
  cases a with
  | none => simp [code,advance,rowPower]
  | some v =>
    simp [code,advance,rowPower,Pi.single_apply,add_mul,sum_add_distrib,ite_mul]

def specialize (s : Finset (V → ℕ)) (b : V → ℕ)
    (u : (V → ℕ) → MvPolynomial ι K) (d : ℕ) :=
  ∑ m ∈ s, if code b m = d then u m else 0

theorem specialize_row (s : Finset (V → ℕ)) (b : V → ℕ)
    (A : Option V → MvPolynomial ι K) (u : (V → ℕ) → MvPolynomial ι K) (d : ℕ) :
    ∑ a, coefficientRow A (rowPower b) (specialize s b u) d a =
      ∑ m ∈ s, ∑ a, if code b (advance m a) = d then A a * u m else 0 := by
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun a _ => ?_
  rw [coefficientRow]
  split
  · rename_i h
    rw [specialize,mul_sum]
    apply sum_congr rfl
    intro m _
    rw [code_advance,mul_ite,mul_zero]
    simp only [show code b m = d - rowPower b a ↔ code b m + rowPower b a = d by omega]
  · rename_i h
    symm
    refine sum_eq_zero fun m _ => ?_
    rw [code_advance,ite_eq_right (by omega)]

def VectorKernel (s : Finset (V → ℕ)) (A : Option V → MvPolynomial ι K)
    (L : Submodule K (MvPolynomial ι K)) (u : (V → ℕ) → MvPolynomial ι K) : Prop :=
  ∀ e : V → ℕ, (∑ m ∈ s, ∑ a, if advance m a = e then A a * u m else 0) ∈ L

theorem VectorKernel.specialize_mem {s : Finset (V → ℕ)}
    {A : Option V → MvPolynomial ι K} {L : Submodule K (MvPolynomial ι K)}
    {u : (V → ℕ) → MvPolynomial ι K} (h : VectorKernel s A L u)
    (b : V → ℕ) (hi : Set.InjOn (code b)
      (↑(s.biUnion fun m => univ.image (advance m)))) (d : ℕ) :
    (∑ a, coefficientRow A (rowPower b) (specialize s b u) d a) ∈ L := by
  rw [specialize_row]
  by_cases hx : ∃ m ∈ s, ∃ a, code b (advance m a) = d
  · obtain ⟨m,hm,a,rfl⟩ := hx
    convert h (advance m a) using 1
    refine sum_congr rfl fun k hk => sum_congr rfl fun j _ => ?_
    have he : code b (advance k j) = code b (advance m a) ↔ advance k j = advance m a :=
      ⟨fun eq => hi (mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ (mem_univ j)⟩)
        (mem_biUnion.mpr ⟨m,hm,mem_image_of_mem _ (mem_univ a)⟩) eq,congrArg _⟩
    simp only [he]
  push Not at hx
  refine L.sum_mem fun m hm => L.sum_mem fun a _ => ?_
  rw [ite_eq_right (hx m hm a)]
  exact L.zero_mem

variable [Fintype ι] {P : ι → Poly ι} {B : Set (ι → ℝ)} {J : Family ι K}

/-- Injectivity over the polynomial ring in the independent coefficients,
expressed on a finite but otherwise arbitrary support. The threshold is
uniform in that support. -/
theorem generic_kernel (hc : IsCompact B) (hb : B ⊆ Set.Ici 0)
    (hj : Stable P J) (hle : J ≤ space K P B) (i : ι) (f : MvPolynomial ι K)
    (hf : f ∈ slice K (P i).body) :
    ∃ r, ∀ n : ι →₀ ℕ, r ≤ n i → ∀ s : Finset ((P i).verts → ℕ),
      ∀ u : ((P i).verts → ℕ) → MvPolynomial ι K,
      (∀ m ∈ s, u m ∈ space K P B n) →
      VectorKernel s (rowAction (P i) f) (J (n + step i)) u →
      ∀ m ∈ s, u m ∈ J n := by
  classical
  obtain ⟨r,hr⟩ := kronecker_row hc hb hj hle i f hf
  refine ⟨r,?_⟩
  intro n hn s u hu hk
  let t := s.biUnion fun m => univ.image (advance m)
  obtain ⟨b,he,hi⟩ := hr t
  have hw (d : ℕ) : specialize s b u d ∈ space K P B n := by
    refine Submodule.sum_mem _ fun m hm => ?_
    split
    · exact hu m hm
    exact Submodule.zero_mem _
  have ht (d : ℕ) (hd : s.sup (code b) + 1 ≤ d) : specialize s b u d ∈ J n := by
    refine Submodule.sum_mem _ fun m hm => ?_
    have hlt : code b m < d := lt_of_le_of_lt (le_sup hm) hd
    rw [ite_eq_right hlt.ne]
    exact Submodule.zero_mem _
  have ha := hi n hn _ hw ⟨_,ht⟩ (hk.specialize_mem b he)
  intro m hm
  have h := ha (code b m)
  have hs : (s : Set ((P i).verts → ℕ)) ⊆ t :=
    fun y hy => mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨none,mem_univ _,rfl⟩⟩
  rw [specialize,sum_eq_single_of_mem m hm,ite_eq_left rfl] at h
  · exact h
  intro j hj' hne
  exact ite_eq_right fun h => hne (he (hs hj') (hs hm) h)

end AlgebraicLifting.MixedVolume
