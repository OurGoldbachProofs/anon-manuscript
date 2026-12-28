import ErdosHajnalBlockadesAndSixVertexSystems.EhbBTreeExtraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Sparse trees yield a maximum-degree conclusion after trimming at most half
the vertices. In particular it is enough to take 2^k ≥ 8r. -/
theorem rodl_threshold [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {S : Finset V} {p k r : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hr : 0 < r) (hlen : 8*r ≤ 2^k)
    (hs : treeCost (Fintype.card U) k (2*k) * p ≤ S.card) :
    ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ T ⊆ S, p ≤ T.card ∧ SparseRows F T T r := by
  obtain ⟨F,hF,X,hx,hX⟩ := free_sparse_tree hf hp hs
  obtain ⟨T,ht,hT,low⟩ := tree_low_degree hX hp hk le_rfl
  have hn : r * (4 * p) ≤ T.card := by
    have h₁ := (Nat.mul_le_mul_right p hlen).trans ((tree_card hX).ge.trans hT)
    rw [mul_assoc] at h₁
    rw [mul_left_comm]
    omega
  refine ⟨F,hF,T,ht.trans hx,?_,?_⟩
  · exact (show p ≤ 4*p by omega).trans ((Nat.le_mul_of_pos_left _ hr).trans hn)
  · exact fun _ h => (Nat.mul_lt_mul_of_pos_left (low _ h) hr).trans_le hn

theorem row_singleton (G : SimpleGraph V) (x : V) : rowIn G x {x} = ∅ := by
  ext y
  simp only [rowIn_spec, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨rfl,e⟩
  exact e.ne rfl

theorem rodl_integral [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) (S : Finset V) {k r : ℕ}
    (hk : 0 < k) (hr : 0 < r) (hlen : 8*r ≤ 2^k) :
    ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ T ⊆ S,
      S.card ≤ 2 * treeCost (Fintype.card U) k (2*k) * T.card ∧ SparseRows F T T r := by
  let C := treeCost (Fintype.card U) k (2*k)
  have hc : 0 < C := treeCost_pos _ _ _
  by_cases h : S.card < C
  · by_cases h₀ : S.card = 0
    · exact ⟨G,Or.inl rfl,∅,Finset.empty_subset _,by simp [h₀],by simp [SparseRows]⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨G,Or.inl rfl,{x},Finset.singleton_subset_iff.mpr hx,?_,?_⟩
    · rw [Finset.card_singleton,mul_one]
      change S.card ≤ 2*C
      omega
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst y
      simp [row_singleton]
  have hp : 0 < S.card / C := Nat.div_pos (by omega) hc
  obtain ⟨F,hF,T,ht,hT,hsp⟩ := rodl_threshold hf hp hk hr hlen (Nat.mul_div_le S.card C)
  refine ⟨F,hF,T,ht,?_,hsp⟩
  have h' : S.card / C < 2*T.card := by omega
  have h'' := (Nat.div_lt_iff_lt_mul hc).mp h'
  rw [mul_right_comm] at h''
  exact h''.le

/-- Rödl's induced-subgraph theorem with a local maximum-degree guarantee,
uniform over all finite vertex sets of all host graphs. -/
theorem rodl [Fintype U] (H : SimpleGraph U) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) (G : SimpleGraph V), InducedFree H G →
      ∀ S : Finset V, ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ T ⊆ S,
        δ * S.card ≤ T.card ∧ ∀ x ∈ T, ((rowIn F x T).card : ℝ) < ε * T.card := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / ε)
  have hr' : 0 < r := by exact_mod_cast (div_pos zero_lt_one he).trans hr
  let k := 8*r
  let C := 2 * treeCost (Fintype.card U) k (2*k)
  have hc : 0 < C := Nat.mul_pos (by decide) (treeCost_pos _ _ _)
  refine ⟨1 / C,by positivity,?_⟩
  intro V G hf S
  obtain ⟨F,hF,T,ht,hT,hsp⟩ := rodl_integral hf S (k := k) (by unfold k; omega)
    hr' Nat.lt_two_pow_self.le
  refine ⟨F,hF,T,ht,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hT
  · intro x hx
    have ht' : (r:ℝ) * (rowIn F x T).card < T.card := by exact_mod_cast hsp x hx
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (r:ℝ))
    have h' := (div_lt_iff₀ he).mp hr
    rw [← mul_assoc]
    exact ht'.trans_le (le_mul_of_one_le_left (by positivity) h'.le)

end Ehb
