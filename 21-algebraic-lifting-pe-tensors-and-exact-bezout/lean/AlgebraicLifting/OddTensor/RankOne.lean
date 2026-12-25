import AlgebraicLifting.OddTensor.RankOneSupport
import AlgebraicLifting.OddTensor.Hamming

/-!
A homogeneous linear family can meet the rank-one locus only on independent
parameter lines. Counting the nonzero points of these lines gives the sharp
bound, attained by the diagonal family.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open Finset MvPolynomial MulAction
variable {A K S I : Type} [Field K] [Fintype A] {d p e : ℕ}
    {G : Subgroup (Equiv.Perm (Fin (d+1)))}

theorem rank_one_description
    (hG : IsPretransitive G (Fin (d+1))) (T : (Fin (d+1) → A) → MvPolynomial A K)
    (hi : PositionInvariant G T) (hd : ∀ i, T (fun _ => i) = X i)
    (t : A → K) (ht : t ≠ 0) (hr : (flat (eval t ∘ T)).rank ≤ 1) :
    ∃ (c : K) (v : A → K), c ≠ 0 ∧ v ≠ 0 ∧
      (∀ a, eval t (T a) = c * ∏ j, v (a j)) ∧ (∀ i, t i = c * v i ^ (d+1)) := by
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  have he (i) : (eval t ∘ T) (fun _ => i) = t i := by simp [hd]
  have hpos (k : Fin (d+1)) : ∃ u : Equiv.Perm (Fin (d+1)), u 0 = k ∧
      ∀ a, (eval t ∘ T) (a ∘ u) = (eval t ∘ T) a := by
    obtain ⟨g, hg⟩ := exists_smul_eq G (0 : Fin (d+1)) k
    exact ⟨g.val, hg, fun a => congrArg (eval t) (hi a g)⟩
  obtain ⟨v, hv⟩ := pureOfRankOne (eval t ∘ T) hpos hr j (by rwa [he])
  have hx (i) : t i = t j * v i ^ (d+1) := by
    simpa only [he, prod_const, card_univ, Fintype.card_fin] using hv (fun _ => i)
  refine ⟨t j, v, hj, ?_, ?_, hx⟩
  · intro h
    exact hj (by simpa [h] using hx j)
  · intro a
    rw [← he j]
    exact hv a

variable [Fact p.Prime] [CharP K p]

/-- Each new nonzero point in the span lies on a line already represented. -/
theorem rank_one_line [Fintype I] {G : Subgroup (Equiv.Perm (Fin (d+2)))}
    (hm : d+2 = p ^ e) (hG : IsPretransitive G (Fin (d+2)))
    (T : (Fin (d+2) → A) → MvPolynomial A K) (hT : ∀ a, (T a).IsHomogeneous 1)
    (hi : PositionInvariant G T) (hd : ∀ i, T (fun _ => i) = X i)
    (u : I → A → K) (hu : LinearIndependent K u)
    (hr : ∀ i, (flat (eval (u i) ∘ T)).rank ≤ 1) (t : A → K)
    (hs : t ∈ Submodule.span K (Set.range u)) (ht : t ≠ 0)
    (hr' : (flat (eval t ∘ T)).rank ≤ 1) :
    ∃ (i : I) (b : K), b ≠ 0 ∧ t = b • u i := by
  choose c v hc hv he hx using fun i =>
    rank_one_description hG T hi hd (u i) (hu.ne_zero i) (hr i)
  have hv' := independent_before_frobenius hm hu hc hx
  obtain ⟨C₀, w, hC, hw, he', hx'⟩ := rank_one_description hG T hi hd t ht hr'
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hs
  obtain ⟨i, hgi⟩ : ∃ i, g i ≠ 0 := by
    by_contra! h
    exact ht (by rw [← hg]; simp [h])
  have eq (a : Fin (d+2) → A) : (∑ i, (g i * c i) * ∏ j, v i (a j)) = C₀ * ∏ j, w (a j) := by
    have hlin := homogeneous_eval_sum (T a) (hT a) g u
    rw [hg, he'] at hlin
    simpa only [he, mul_assoc] using hlin.symm
  obtain ⟨b, hb⟩ := line_of_proportional_tails hw (hv i)
    (tensor_tail_minors hv' hC eq (mul_ne_zero hgi (hc i)))
  have hb' : b ≠ 0 := fun h => hw (by rw [hb, h, zero_smul])
  refine ⟨i, C₀ * b ^ (d+2) / c i, div_ne_zero (mul_ne_zero hC (pow_ne_zero _ hb')) (hc i),
    funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hx', hb, Pi.smul_apply, smul_eq_mul, mul_pow, hx,
    ← mul_assoc _ (c i), div_mul_cancel₀ _ (hc i), mul_assoc]

variable [Fintype K] [Fintype S]

/-- Point count for any injective list of rank-at-most-one hits, including zero. -/
theorem rank_one_bound {G : Subgroup (Equiv.Perm (Fin (d+2)))}
    (hm : d+2 = p ^ e) (hG : IsPretransitive G (Fin (d+2)))
    (T : (Fin (d+2) → A) → MvPolynomial A K) (hT : ∀ a, (T a).IsHomogeneous 1)
    (hi : PositionInvariant G T) (hd : ∀ i, T (fun _ => i) = X i)
    (t : S → A → K) (ht : Function.Injective t)
    (hr : ∀ s, (flat (eval (t s) ∘ T)).rank ≤ 1) :
    Fintype.card S ≤ 1 + Fintype.card A * (Fintype.card K - 1) := by
  classical
  obtain ⟨J, f, hf, he, hu⟩ := exists_linearIndependent' K t
  let := Fintype.ofInjective f hf
  have hj : Fintype.card J ≤ Fintype.card A := by
    simpa only [Module.finrank_pi] using hu.fintype_card_le_finrank
  let read : Option (J × {x : K // x ≠ 0}) → A → K
    | none => 0
    | some (i, x) => x.val • (t (f i))
  have cover (s : S) : ∃ c, read c = t s := by
    by_cases hs : t s = 0
    · exact ⟨none, hs.symm⟩
    have mem : t s ∈ Submodule.span K (Set.range (t ∘ f)) := by
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self s)
    obtain ⟨i, b, hb, h⟩ := rank_one_line hm hG T hT hi hd (t ∘ f) hu (fun i => hr (f i))
      (t s) mem hs (hr s)
    exact ⟨some (i, ⟨b, hb⟩), h.symm⟩
  choose code hc using cover
  have hc' : Function.Injective code := fun s u h =>
    ht ((hc s).symm.trans ((congrArg read h).trans (hc u)))
  apply (Fintype.card_le_of_injective code hc').trans
  rw [Fintype.card_option, Fintype.card_prod, card_nonzero, add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _

open scoped Classical in
/-- The exact linear rank-one inequality for the whole locus. -/
theorem rank_one_count {G : Subgroup (Equiv.Perm (Fin (d+2)))}
    (hm : d+2 = p ^ e) (hG : IsPretransitive G (Fin (d+2)))
    (T : (Fin (d+2) → A) → MvPolynomial A K) (hT : ∀ a, (T a).IsHomogeneous 1)
    (hi : PositionInvariant G T) (hd : ∀ i, T (fun _ => i) = X i) :
    #{t : A → K | (flat (eval t ∘ T)).rank ≤ 1} ≤
      1 + Fintype.card A * (Fintype.card K - 1) := by
  rw [← Fintype.card_subtype]
  exact rank_one_bound hm hG T hT hi hd Subtype.val Subtype.val_injective (fun s => s.property)

end AlgebraicLifting.OddTensor
