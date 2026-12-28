import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeException

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

theorem treeLowPairObstruction (hn : 3 ≤ Fintype.card V) (hf : ¬VertexReconstructible G)
    (x y : V) (d : ℕ) (hr : ∀ v, v ≠ x → v ≠ y → valence G v = d)
    (hx : d = valence G x + 1) (hy : d = valence G y + 1) :
    ∀ c, G.Adj c x → ¬G.Adj c y := by
  intro c hc hd
  apply hf
  apply treeCardSeparation hn c
  intro a b ha _ hb
  have he := hr b (fun h => hb (h.symm ▸ hc)) (fun h => hb (h.symm ▸ hd))
  by_cases e : a = x
  · rw [e]
    omega
  by_cases f : a = y
  · rw [f]
    omega
  rw [hr a e f]
  omega

theorem treeHighPairObstruction (hn : 3 ≤ Fintype.card V) (hf : ¬VertexReconstructible G)
    (x y : V) (d : ℕ) (hr : ∀ v, v ≠ x → v ≠ y → valence G v = d)
    (hx : valence G x = d + 1) (hy : valence G y = d + 1) :
    ∀ c, G.Adj c x ∨ G.Adj c y := by
  intro c
  by_contra! h
  apply hf
  apply treeCardSeparation hn c
  intro a b ha _ _
  have he := hr a (fun e => h.1 (e ▸ ha)) (fun e => h.2 (e ▸ ha))
  by_cases e : b = x
  · rw [e]
    omega
  by_cases f : b = y
  · rw [f]
    omega
  rw [hr b e f]
  omega

theorem treeLowPairDense (hn : 3 ≤ Fintype.card V) (x y : V) (d : ℕ)
    (hr : ∀ v, v ≠ x → v ≠ y → valence G v = d)
    (hx : d = valence G x + 1) (hy : d = valence G y + 1)
    (hs : Fintype.card V < 2 * d) (hne : x ≠ y) : VertexReconstructible G := by
  by_contra hf
  have h := treeLowPairObstruction hn hf x y d hr hx hy
  have hxy := treeOutlier_ambiguity hn hf x y d hr
  have hnon : ¬G.Adj x y := by rcases hxy with ⟨_,he⟩|⟨he,_⟩ <;> first | exact he | omega
  classical
  have he : (∑ v, (link G x v + link G y v + (if v = x then 1 else 0) +
      (if v = y then 1 else 0))) ≤ ∑ _ : V, (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hx' : v = x
    · simp [hx', hne, link, G.adj_comm y x, hnon]
    by_cases hy' : v = y
    · simp [hy', hne.symm, link, hnon]
    rw [ite_eq_right hx', ite_eq_right hy', add_zero, add_zero, link_flip G x v, link_flip G y v]
    by_cases e : G.Adj v x
    · simp [link, e, h v e]
    · simp [link, e]
      split <;> decide
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at he
  unfold valence at hx hy
  omega

theorem treeHighPairSparse (hn : 3 ≤ Fintype.card V) (x y : V) (d : ℕ)
    (hr : ∀ v, v ≠ x → v ≠ y → valence G v = d)
    (hx : valence G x = d + 1) (hy : valence G y = d + 1)
    (hs : 2 * (d + 1) < Fintype.card V) : VertexReconstructible G := by
  by_contra hf
  have h := treeHighPairObstruction hn hf x y d hr hx hy
  have he : (∑ _ : V, (1 : ℕ)) ≤ ∑ v, (link G x v + link G y v) := by
    apply Finset.sum_le_sum
    intro v _
    rw [link_flip G x v,link_flip G y v]
    rcases h v with e|e
    · rw [(link_one _ _ _).mpr e]
      omega
    · rw [(link_one _ _ _).mpr e]
      omega
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_add_distrib] at he
  unfold valence at hx hy
  omega

end GraphReconstructionDeckAndAlgebraicSystems
