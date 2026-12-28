import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeRecognition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

-- An absent spoke in the image supplies an entire path in the centre-deleted card.
theorem treeFindLeg (hc : H.Connected) (hp : TreeCardMap G H c p)
    (ha : G.Adj c a) (hn : ¬H.Adj (p c) (p a)) :
    ∃ (n : ℕ) (f : ℕ → V), 0 < n ∧ f n = a ∧ H.Adj (p c) (p (f 0)) ∧
      (∀ i ≤ n, f i ≠ c) ∧ (∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) ∧
      ∀ i < n, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨w,hw⟩ := hc.exists_isPath (p c) (p a)
  have hl : 1 < w.length := by
    have h₀ : w.length ≠ 0 := by
      intro e
      have h := w.getVert_length
      rw [e,w.getVert_zero] at h
      exact ha.ne (p.injective h)
    have h₁ : w.length ≠ 1 := by
      intro e
      apply hn
      simpa only [w.getVert_zero, show 0 + 1 = w.length by omega, w.getVert_length] using
        w.adj_getVert_succ (i := 0) (by omega)
    omega
  let f (i : ℕ) := p.symm (w.getVert (i + 1))
  have hne (i) (hi : i ≤ w.length - 1) : f i ≠ c := by
    intro e
    have he : w.getVert (i + 1) = w.getVert 0 := by
      simpa [f] using congrArg p e
    have := hw.getVert_injOn (show i + 1 ≤ w.length by omega) (Nat.zero_le _) he
    omega
  refine ⟨w.length - 1, f, by omega, ?_, ?_, hne, ?_, ?_⟩
  · simp [f, Nat.sub_add_cancel hl.le]
  · simpa [f] using w.adj_getVert_succ (i := 0) (by omega)
  · intro i hi j hj he
    have he' : w.getVert (i + 1) = w.getVert (j + 1) := p.symm.injective he
    have := hw.getVert_injOn (show i + 1 ≤ w.length by omega)
      (show j + 1 ≤ w.length by omega) he'
    omega
  · intro i hi
    apply (hp _ _ (hne _ hi.le) (hne _ hi)).mpr
    simpa [f] using w.adj_getVert_succ (i := i + 1) (by omega)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable {n : ℕ} {f : ℕ → V}

theorem treeLeg_unique (h : G.IsAcyclic) (ha : G.Adj c (f n))
    (hne : ∀ i ≤ n, f i ≠ c)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1))) :
    ∀ i ≤ n, G.Adj c (f i) → i = n := by
  let D := G.deleteEdges {s(c, f n)}
  have hem (i) (hi : i < n) : D.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hadj i hi, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    exact not_or.mpr ⟨fun e => hne i hi.le e.1, fun e => hne _ hi e.2⟩
  have go (i : ℕ) (hi : i ≤ n) : D.Reachable (f i) (f n) := by
    induction hi using Nat.decreasingInduction with
    | self => exact .rfl
    | of_succ i hi ih => exact (hem i hi).reachable.trans ih
  intro i hi he
  by_contra hf
  have ht : D.Adj c (f i) := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨he, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.congr_right]
    exact fun hz => hf (hinj i hi n le_rfl hz)
  exact SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h ha)
    (ht.reachable.trans (go i hi))

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable {n : ℕ} {f : ℕ → V}

variable [Fintype V]

theorem treeLeg_neighbors (hp : TreeCardMap G H c p)
    (hg : ∀ i ≤ n, valence G (f i) ≤ 2)
    (hh : valence H (p (f 0)) ≤ 2)
    (hn : 0 < n) (ha : G.Adj c (f n)) (hb : H.Adj (p c) (p (f 0)))
    (hne : ∀ i ≤ n, f i ≠ c)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1)))
    (i : ℕ) (hi : i ≤ n) (y : V) (hy : y ≠ c) (he : G.Adj (f i) y) :
    (0 < i ∧ f (i - 1) = y) ∨ (i < n ∧ f (i + 1) = y) := by
  by_cases hz : i = 0
  · subst i
    have hp₁ := p.injective.ne (hne 1 hn)
    have e₁ := (hp _ _ (hne 0 hi) (hne 1 hn)).mp (hadj 0 hn)
    have e₂ := (hp _ _ (hne 0 hi) hy).mp he
    have e := treeTwoNeighbors hh hb.symm e₁ hp₁.symm e₂
    exact Or.inr ⟨hn, (p.injective (e.resolve_left (p.injective.ne hy))).symm⟩
  have left : G.Adj (f i) (f (i - 1)) := by
    have h := (hadj (i - 1) (by omega)).symm
    rwa [Nat.sub_add_cancel (by omega)] at h
  by_cases hlast : i = n
  · subst i
    have e := treeTwoNeighbors (hg _ le_rfl) ha.symm left (hne _ (by omega)).symm he
    exact Or.inl ⟨hn, (e.resolve_left hy).symm⟩
  have hdiff : f (i - 1) ≠ f (i + 1) := by
    intro e
    have := hinj (i - 1) (by omega) (i + 1) (by omega) e
    omega
  rcases treeTwoNeighbors (hg _ hi) left (hadj i (by omega)) hdiff he with h|h
  · exact Or.inl ⟨by omega,h.symm⟩
  · exact Or.inr ⟨by omega,h.symm⟩

end GraphReconstructionDeckAndAlgebraicSystems
