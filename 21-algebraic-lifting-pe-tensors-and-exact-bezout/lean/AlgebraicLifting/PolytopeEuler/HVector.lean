import AlgebraicLifting.PolytopeEuler.Roof

/-! The boundary h-vector and the contribution of a Boolean interval in
a shelling. X^k (1-X)^(d-k) is the weight of a face with k vertices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.PolytopeEuler

open Module Finset Filter Topology

open scoped Classical Pointwise
open Polynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Finset E}

def hTerm (d k : ℕ) : ℤ[X] := X^k * (1-X)^(d-k)

def hPoly (s : Finset E) : ℤ[X] := ∑ a ∈ boundary s, hTerm (dim s) a.card

def h (s : Finset E) (k : ℕ) : ℤ := (hPoly s).coeff k

theorem constant_power (n : ℕ) : ((1-X : ℤ[X])^n).coeff 0 = 1 := by
  rw [← Polynomial.constantCoeff_apply,map_pow,map_sub,map_one,Polynomial.constantCoeff_apply,coeff_X]
  simp

theorem h_zero (s : Finset E) : h s 0 = 1 := by
  rw [h,hPoly,finsetSum_coeff,sum_eq_single_of_mem ∅ (empty_mem s)]
  · simp [hTerm,constant_power]
  intro a _ ha
  rw [hTerm,coeff_X_pow_mul',ite_eq_right (by simp [ha])]

theorem linear_term (d : ℕ) : (((1-X : ℤ[X])^d).coeff 1) = -(d : ℤ) := by
  induction d with
  | zero => rw [pow_zero,Polynomial.coeff_one]; simp
  | succ d ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub,ih,coeff_mul_X]
    simp [constant_power]
    ring

theorem hTerm_first (d k : ℕ) :
    (hTerm d k).coeff 1 = (if k = 1 then 1 else 0) - (if k = 0 then (d : ℤ) else 0) := by
  rw [hTerm,coeff_X_pow_mul']
  rcases k with _|_|k
  · simp [linear_term]
  · simp [constant_power]
  simp

theorem h_one (hs : Reduced s) (hd : 0 < dim s) : h s 1 = (s.card : ℤ) - dim s := by
  have hc : ((boundary s).filter fun a => a.card = 1).card = s.card := by
    symm
    refine card_bij (fun y _ => ({y} : Finset E)) ?_ (fun _ _ _ _ e => singleton_injective e) ?_
    · intro y hy
      have hn : ({y} : Finset E) ≠ s := fun e => by rw [← e,dim_singleton] at hd; omega
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hn,hs _ hy⟩), card_singleton _⟩
    intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    obtain ⟨y,rfl⟩ := card_eq_one.mp hc
    exact ⟨y,boundary_sub ha (mem_singleton_self _),rfl⟩
  rw [h,hPoly,finsetSum_coeff]
  simp_rw [hTerm_first]
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,hc,nsmul_eq_mul,mul_one]
  have he : ((boundary s).filter fun a => a.card = 0) = {∅} := by
    ext a
    simp only [mem_filter,card_eq_zero,mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ empty_mem s,h⟩⟩
  rw [he,sum_singleton]

theorem h_from_f [FiniteDimensional ℝ E] (hs : s.Nonempty) (hc : Simplicial s) :
    hPoly s = hTerm (dim s) 0 +
      ∑ i ∈ range (dim s), (f s i) • hTerm (dim s) (i+1) := by
  have h₀ : ∅ ∉ (faces s).erase s :=
    fun h => (face_nonempty hs (mem_erase.mp h).2).ne_empty rfl
  rw [hPoly,boundary,sum_insert h₀,card_empty]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := (faces s).erase s) (t := range (dim s)) (g := dim)
    (fun _ ha => mem_range.mpr (dim_lt hs (mem_erase.mp ha).2 (mem_erase.mp ha).1))]
  refine sum_congr rfl fun i hi => ?_
  have he : ((faces s).erase s).filter (fun t => dim t = i) = layer s i := by
    ext t
    rw [mem_filter,mem_erase,mem_layer]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => (mem_range.mp hi).ne (e ▸ h.2.symm),h.1⟩,h.2⟩⟩
  rw [sum_congr rfl (show ∀ a ∈ ((faces s).erase s).filter (fun t => dim t = i),
      hTerm (dim s) a.card = hTerm (dim s) (i+1) from fun a h => by
        rw [hc.simplex _ (mem_filter.mp h).1,(mem_filter.mp h).2]),sum_const,he]
  rfl

section Boolean

variable {α : Type} [DecidableEq α] {T R A : Finset α}

def interval (R T : Finset α) := (T \ R).powerset.image fun U => R ∪ U

theorem mem_interval (h : R ⊆ T) : A ∈ interval R T ↔ R ⊆ A ∧ A ⊆ T := by
  constructor
  · intro h'
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h'
    exact ⟨subset_union_left,union_subset h (Subset.trans (mem_powerset.mp hU) sdiff_subset)⟩
  rintro ⟨hr,ht⟩
  exact mem_image.mpr ⟨A \ R, mem_powerset.mpr (sdiff_subset_sdiff ht (Subset.refl _)),
    union_sdiff_of_subset hr⟩

theorem interval_sum (h : R ⊆ T) :
    ∑ A ∈ interval R T, hTerm T.card A.card = (X : ℤ[X])^R.card := by
  have hd (U) (hU : U ∈ (T \ R).powerset) : Disjoint R U :=
    Disjoint.mono_right (mem_powerset.mp hU) disjoint_sdiff
  have hi : Set.InjOn (fun U => R ∪ U) ((T \ R).powerset : Set (Finset α)) := by
    intro U hU W hW e
    exact (union_sdiff_cancel_left (hd U hU)).symm.trans
      ((congrArg (· \ R) e).trans (union_sdiff_cancel_left (hd W hW)))
  have hp := prod_add (fun _ : α => (X : ℤ[X])) (fun _ => 1-X) (T \ R)
  simp only [prod_const] at hp
  have h₁ : ((X : ℤ[X]) + (1-X)) ^ (T \ R).card = 1 := by simp
  rw [interval,sum_image hi,← mul_one ((X : ℤ[X]) ^ R.card),← h₁,hp,mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [hTerm,card_union_of_disjoint (hd _ hU),pow_add,mul_assoc,
    card_sdiff_of_subset (mem_powerset.mp hU),card_sdiff_of_subset h,Nat.sub_sub]

end Boolean

end AlgebraicLifting.PolytopeEuler

