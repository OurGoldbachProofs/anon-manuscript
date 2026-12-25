import AlgebraicLifting.Intersection.GradedPeel

/-! # Vanishing in high degrees from a condition on prime ideals -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MvPolynomial MixedVolume Finset

variable {β ι K : Type} [Fintype β] [Fintype ι] [Field K] (P : β → MixedVolume.Poly ι)

abbrev Choice := (j : β) → (P j).verts

theorem peel_all (s : Finset β) (N : ℕ) {n : β →₀ ℕ}
    (hn : ∀ j ∈ s, N * ((P j).verts.card + 1) ≤ n j)
    {x : ι → ℕ} (hx : embed x ∈ body P n) :
    ∃ v : Choice P, (∏ j ∈ s, ray P K j (v j)) ^ N ∣ tag P (atom_mem K hx) := by
  classical
  induction s using Finset.induction_on generalizing n x with
  | empty =>
    exact ⟨fun j => Classical.choice (P j).ne.to_subtype, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,y,hy,he⟩ := peel_dvd P (K := K) i N (hn i (mem_insert_self _ _)) hx
    obtain ⟨v,hv⟩ := ih (n := n - Finsupp.single i N) (fun j hj => by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction),
        tsub_zero]
      exact hn j (mem_insert_of_mem hj)) hy
    let w := Function.update v i u
    have heq : ∏ j ∈ s, ray P K j (w j) = ∏ j ∈ s, ray P K j (v j) := by
      apply prod_congr rfl
      intro j hj
      rw [show w j = v j from Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _]
    refine ⟨w, ?_⟩
    rw [prod_insert hi, heq, show w i = u from Function.update_self .., mul_pow, he]
    exact mul_dvd_mul_left _ hv

theorem high_vanishing (I : Ideal (ring P K))
    (h : ∀ M : Ideal (ring P K), M.IsPrime → I ≤ M →
      (∀ j, ∃ v : (P j).verts, ray P K j v ∉ M) → False) :
    ∃ a : β →₀ ℕ, ∀ n ≥ a, ∀ x : ι → ℕ, ∀ hx : embed x ∈ body P n,
      tag P (atom_mem K hx) ∈ I := by
  classical
  let d (v : Choice P) := ∏ j, ray P K j (v j)
  have hr (v : Choice P) : d v ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro M ⟨hM,hp⟩
    by_contra hn
    exact h M hp hM (fun j => ⟨v j, fun hj =>
      hn (M.mem_of_dvd (dvd_prod_of_mem _ (mem_univ j)) hj)⟩)
  choose k hk using fun v => Ideal.mem_radical_iff.mp (hr v)
  let N := univ.sup k
  refine ⟨Finsupp.equivFunOnFinite.symm (fun j => N * ((P j).verts.card + 1)), ?_⟩
  intro n hn x hx
  obtain ⟨v,hv⟩ := peel_all P (K := K) univ N (fun j _ => by simpa using hn j) hx
  exact I.mem_of_dvd ((pow_dvd_pow (d v) (le_sup (f := k) (mem_univ v))).trans hv) (hk v)

end AlgebraicLifting.Intersection.Graded
