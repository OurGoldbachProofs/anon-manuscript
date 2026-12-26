import AlgebraicLifting.PolytopeEuler.Lefschetz

/-! The second g-number counts the edges in excess of the lower bound.
It attains its upper bound precisely when every pair spans an edge. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical
open Polynomial

theorem quadratic_term (d : ℕ) :
    ((1-X : ℤ[X])^d).coeff 2 = ((d.choose 2) : ℤ) := by
  induction d with
  | zero => rw [pow_zero,Polynomial.coeff_one]; simp
  | succ d ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub,ih,coeff_mul_X,linear_term,
      Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,sub_neg_eq_add,add_comm]

theorem twice_choose (d : ℕ) :
    2 * ((d.choose 2) : ℤ) = d * ((d : ℤ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    linarith

theorem hTerm_second (d k : ℕ) :
    (hTerm d k).coeff 2 = (if k = 2 then 1 else 0) -
      (if k = 1 then ((d - 1 : ℕ) : ℤ) else 0) + (if k = 0 then ((d.choose 2) : ℤ) else 0) := by
  rw [hTerm,coeff_X_pow_mul']
  rcases k with _|_|_|k
  · simp [quadratic_term]
  · simp [linear_term]
  · simp [constant_power]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Finset E}

omit [FiniteDimensional ℝ E] in
theorem Simplicial.rank_filter (hc : Simplicial s) (i : ℕ) (hi : i < dim s) :
    ((boundary s).filter fun a => a.card = i+1) = layer s i := by
  ext a
  rw [mem_filter,mem_layer]
  constructor
  · rintro ⟨ha,he⟩
    have hm := (mem_insert.mp ha).resolve_left (fun h => by rw [h,card_empty] at he; omega)
    exact ⟨(mem_erase.mp hm).2,Nat.succ.inj ((hc.simplex _ hm).symm.trans he)⟩
  rintro ⟨ha,he⟩
  have hm : a ∈ (faces s).erase s := mem_erase.mpr ⟨fun h => by rw [h] at he; omega,ha⟩
  exact ⟨mem_insert_of_mem hm,(hc.simplex a hm).trans (congrArg Nat.succ he)⟩

theorem h_two (hs : s.Nonempty) (hc : Simplicial s) (hd : 2 ≤ dim s) :
    h s 2 = (f s 1 : ℤ) - s.card * ((dim s : ℤ)-1) + ((dim s).choose 2 : ℕ) := by
  rw [h,hPoly,finsetSum_coeff]
  simp_rw [hTerm_second]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,← sum_filter]
  have he : ((boundary s).filter fun a => a.card = 0) = {∅} := by
    ext a
    simp only [mem_filter,card_eq_zero,mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ empty_mem s,h⟩⟩
  rw [he,sum_singleton,hc.rank_filter 1 (by omega),hc.rank_filter 0 (by omega),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega),Nat.cast_one]
  rw [show (layer s 0).card = s.card from vertex_count hs hc.reduced]
  rfl

omit [FiniteDimensional ℝ E] in
theorem edges_subset (hc : Simplicial s) (hd : 2 ≤ dim s) :
    layer s 1 ⊆ s.powersetCard 2 := by
  rw [← hc.rank_filter _ (by omega)]
  exact fun _ h => mem_powersetCard.mpr ⟨boundary_sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

section Growth

variable {d : ℕ} {A : Finset (Fin d → ℝ)}

theorem g_edge_identity (hc : Simplicial A) (hs : A.Nonempty) (hd : 2 ≤ dim A) :
    g A 2 = (f A 1 : ℤ) - (dim A : ℤ) * A.card + ((dim A + 1).choose 2 : ℕ) := by
  rw [g_pos_index (by decide),h_two hs hc hd,show 2-1 = (1 : ℕ) by decide,h_one hc.reduced (by omega),
    Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
  ring

theorem growth_defect (hc : Simplicial A) (hs : A.Nonempty) (hd : 2 ≤ dim A) :
    g A 1 * (g A 1 + 1) - 2 * g A 2 =
      2 * (((A.card.choose 2 : ℕ) : ℤ) - f A 1) := by
  have he : g A 1 = (A.card : ℤ) - dim A - 1 := by
    rw [g_pos_index (by decide),show 1-1 = (0 : ℕ) by decide,h_zero,h_one hc.reduced (by omega)]
  rw [he,g_edge_identity hc hs hd]
  have h' := twice_choose (dim A + 1)
  rw [Nat.cast_add,Nat.cast_one] at h'
  linarith only [twice_choose A.card,h']

theorem g_growth (hc : Simplicial A) (hs : A.Nonempty) (hd : 2 ≤ dim A) :
    2 * g A 2 ≤ g A 1 * (g A 1 + 1) ∧
    (2 * g A 2 = g A 1 * (g A 1 + 1) ↔ layer A 1 = A.powersetCard 2) := by
  have h := edges_subset hc hd
  have he := growth_defect hc hs hd
  rw [← card_powersetCard,show f A 1 = (layer A 1).card from rfl] at he
  have := card_le_card h
  refine ⟨by omega,fun he' => eq_of_subset_of_card_le h (by omega),?_⟩
  intro h'
  rw [h'] at he
  omega

/-- The numerical M-sequence conditions in dimensions four and five. -/
theorem g_through_five (hc : Simplicial A)
    (hi : (interior (convexHull ℝ (A : Set (Fin d → ℝ)))).Nonempty)
    (hd : 4 ≤ d) (hu : d ≤ 5) :
    (∀ i < d/2, h A i ≤ h A (i+1)) ∧
    0 ≤ g A 1 ∧ 0 ≤ g A 2 ∧ g A 2 ≤ ((g A 1).toNat + 1).choose 2 := by
  have hm : dim A = d := by rw [dim_full hi,finrank_pi,Fintype.card_fin]
  have hg : 0 ≤ g A 1 := sub_nonneg.mpr (first_step hc hi (by omega))
  refine ⟨fun _ h => increasing_through_five hc hi hu h,hg,g_two hc hi hd,?_⟩
  have he := twice_choose ((g A 1).toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg hg] at he
  linarith only [he,(g_growth hc (nonempty_of_full hi) (by omega)).1]

end Growth

end AlgebraicLifting.PolytopeEuler

