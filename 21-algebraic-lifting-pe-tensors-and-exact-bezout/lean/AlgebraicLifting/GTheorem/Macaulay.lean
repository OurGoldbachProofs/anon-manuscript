import AlgebraicLifting.GTheorem.MacaulayFamily

/-! Macaulay necessity for the g-vector via a finite monomial order ideal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.Macaulay

open Finset Module
open scoped Classical


open PolytopeEuler PolytopeEuler.Star HStar

/-- The finite M-sequence criterion. A word is the multiset of variables of a monomial.
The order on words is divisibility. -/
def IsMSequence (b : ℕ → ℤ) (D : ℕ) : Prop :=
  ∃ σ : Type, ∃ M : Finset (Multiset σ), 0 ∈ M ∧ DivisorClosed M ∧
    (∀ w ∈ M, w.card ≤ D) ∧ ∀ k ≤ D, b k = ((level M k).card : ℤ)

variable {d : ℕ} {s : Finset (Fin d → ℝ)}

theorem g_monomials (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty) :
    ∃ M : Finset (Multiset (Row s)), 0 ∈ M ∧ DivisorClosed M ∧
      (∀ w ∈ M, w.card ≤ d/2) ∧ ∀ k ≤ d/2, g s k = ((level M k).card : ℤ) := by
  by_cases hd : d = 0
  · refine ⟨{0},mem_singleton_self _,?_,?_,?_⟩
    · intro u v huv hv
      rw [mem_singleton.mp hv] at huv
      exact mem_singleton.mpr (Multiset.card_eq_zero.mp
        (Nat.eq_zero_of_le_zero (Multiset.card_le_card huv)))
    · intro w hw
      rw [mem_singleton.mp hw,Multiset.card_zero]
      exact Nat.zero_le _
    intro k hk
    rw [show k = 0 from by omega,g_zero,zero_level (mem_singleton_self _),card_singleton,
      Nat.cast_one]
  obtain ⟨o,ho⟩ := hi
  have c : Context s o := ⟨hc,ho,Nat.pos_of_ne_zero hd⟩
  obtain ⟨B⟩ := c.exists_cap
  obtain ⟨q,_,hq,_⟩ := directions c B
  let S := roof_shell c hq
  let hs := valid c B
  refine ⟨family S hs (d/2),family_zero _ _ _,family_closed _ _ _,family_limit _ _ _,?_⟩
  rintro (_|k) hk
  · rw [g_zero,zero_level (family_zero _ _ _),card_singleton,Nat.cast_one]
  rw [family_level _ _ hk,piece_size]
  exact g_quotient c hq k (by omega)

/-- All dimensions, including the constant sequence in dimensions zero and one. -/
theorem g_m_sequence (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty) :
    IsMSequence (g s) (d/2) :=
  ⟨Row s,g_monomials hc hi⟩

theorem simple_m_sequence {n : ℕ} {A : Finset (Fin (n+1) → ℝ)}
    (hc : Simple A) (hi : (interior (convexHull ℝ (A : Set (Fin (n+1) → ℝ)))).Nonempty) :
    IsMSequence (fun k => if k = 0 then 1 else dualNumber A k - dualNumber A (k-1))
      ((n+1)/2) := by
  obtain ⟨t,ht,hit,e⟩ := dual_realization hc hi
  simp only [dualNumber,e]
  exact g_m_sequence ht hit

variable {σ : Type} {M : Finset (Multiset σ)} {k : ℕ}

/-- The variables occurring in any standard word themselves survive in degree one. -/
def factors (h : DivisorClosed M) (v : level M k) : Sym (level M 1) k :=
  ⟨v.val.attach.map (fun x => (⟨{x.val},mem_filter.mpr ⟨h (Multiset.singleton_le.mpr x.property)
    (mem_filter.mp v.property).1,Multiset.card_singleton _⟩⟩ : level M 1)),by
      rw [Multiset.card_map,Multiset.card_attach]
      exact (mem_filter.mp v.property).2⟩

theorem factors_recover (h : DivisorClosed M) (v : level M k) :
    (factors h v).toMultiset.bind Subtype.val = v.val := by
  unfold factors Sym.toMultiset
  rw [Multiset.bind_map]
  exact (Multiset.bind_singleton _ Subtype.val).trans (Multiset.attach_map_val _)

theorem level_bound (h : DivisorClosed M) (k : ℕ) :
    (level M k).card ≤ ((level M 1).card + k - 1).choose k := by
  have hi : Function.Injective (factors h (k := k)) := by
    intro u v he
    exact Subtype.ext (by rw [← factors_recover h u,he,factors_recover])
  simpa only [Fintype.card_coe,Sym.card_sym_eq_choose] using Fintype.card_le_of_injective _ hi

theorem IsMSequence.bound {b : ℕ → ℤ} {D : ℕ} (h : IsMSequence b D)
    (hk : k ≤ D) (hD : 1 ≤ D) :
    b k ≤ ((b 1).toNat + k - 1).choose k := by
  obtain ⟨_,_,_,hm,_,he⟩ := h
  rw [he k hk,he 1 hD,Int.toNat_natCast,Int.ofNat_le]
  exact level_bound hm _

theorem g_bound (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    (hk : k ≤ d/2) (hd : 2 ≤ d) :
    g s k ≤ ((g s 1).toNat + k - 1).choose k :=
  (g_m_sequence hc hi).bound hk (by omega)

theorem g_two_from_generators (hc : Simplicial s)
    (hi : (interior (convexHull ℝ (s : Set (Fin d → ℝ)))).Nonempty)
    (hd : 4 ≤ d) :
    g s 2 ≤ ((g s 1).toNat + 1).choose 2 :=
  g_bound hc hi (by omega) (by omega)

end AlgebraicLifting.GTheorem.Macaulay
