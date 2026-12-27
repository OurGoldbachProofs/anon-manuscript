import TotalColoringConjecture.TccCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G : SimpleGraph V} {v : V → ℕ} {e : V → V → ℕ} {k : ℕ}

def slice (p : Proper G v e) (a : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ e x y = a
  symm := ⟨fun _ _ h => ⟨h.1.symm,(p.sym h.1).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable [Fintype V] [DecidableRel G.Adj]

def frequency (v : V → ℕ) (a : ℕ) := (Finset.univ.filter fun x => v x = a).card

def Conformable (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v : V → ℕ, (∀ x, v x < G.maxDegree + 1) ∧ (∀ ⦃x y⦄, G.Adj x y → v x ≠ v y) ∧
    ((Finset.range (G.maxDegree + 1)).filter fun a =>
      frequency v a % 2 ≠ Fintype.card V % 2).card ≤ ∑ x, (G.maxDegree - G.degree x)

theorem localCount (p : Proper G v e) (a : ℕ) [DecidableRel (slice p a).Adj] (x : V) :
    (if v x = a then 1 else 0) + (slice p a).degree x +
    (if a ∉ colorsAt G v e x then 1 else 0) = 1 := by
  classical
  let J := slice p a
  by_cases h : ∃ y, J.Adj x y
  · obtain ⟨y,r⟩ := h
    have t : J.neighborFinset x = {y} := by
      ext z
      rw [J.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun q => p.inj q.1 r.1 (q.2.trans r.2.symm),fun q => q.symm ▸ r⟩
    have ha : v x ≠ a := fun q => p.inc r.1 (q.trans r.2.symm)
    have hb : a ∈ colorsAt G v e x :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,(G.mem_neighborFinset _ _).mpr r.1,r.2⟩)
    have td : J.degree x = 1 := by rw [SimpleGraph.degree,t,Finset.card_singleton]
    change (if v x = a then 1 else 0) + J.degree x + _ = 1
    simp [ha,hb,td]
  have d : J.degree x = 0 := Nat.eq_zero_of_not_pos (fun q => h ((J.degree_pos_iff_exists_adj x).mp q))
  have b : a ∉ (G.neighborFinset x).image (e x) := by
    intro q
    obtain ⟨y,r,t⟩ := Finset.mem_image.mp q
    exact h ⟨y,(G.mem_neighborFinset _ _).mp r,t⟩
  change (if v x = a then 1 else 0) + J.degree x + _ = 1
  by_cases q : v x = a
  · simp [colorsAt,d,q]
  · simp [colorsAt,d,b,q,Ne.symm q]

theorem Valid.census (t : Valid G k v e) (a : ℕ) :
    ∃ m, frequency v a + 2*m +
      (∑ x, if a ∉ colorsAt G v e x then 1 else 0) = Fintype.card V := by
  classical
  let J := slice t.toProper a
  refine ⟨J.edgeFinset.card,?_⟩
  have q := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => localCount t.toProper a x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, smul_eq_mul,mul_one] at q
  rw [← J.sum_degrees_eq_twice_card_edges]
  exact q

theorem Total.conformable (t : Total G (G.maxDegree+1)) : Conformable G := by
  classical
  obtain ⟨v,e,p⟩ := t
  refine ⟨v,p.vb,fun _ _ q => p.vert q,?_⟩
  let R := Finset.range (G.maxDegree+1)
  let bad := fun a => frequency v a % 2 ≠ Fintype.card V % 2
  calc
    _ = ∑ a ∈ R, if bad a then 1 else (0 : ℕ) := by rw [Finset.sum_boole]; rfl
    _ ≤ ∑ a ∈ R, ∑ x, if a ∉ colorsAt G v e x then 1 else 0 := by
      apply Finset.sum_le_sum
      intro a _
      obtain ⟨m,q⟩ := p.census a
      unfold bad
      split <;> omega
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_notMem_eq_sdiff,
        Finset.card_sdiff_of_subset (p.subset x), Finset.card_range,p.count]
      omega

theorem nonconformable [Nonempty V] (h : ¬ Conformable G) (t : Total G k) :
    G.maxDegree+2 ≤ k := by
  have := t.lower
  have : k ≠ G.maxDegree + 1 := fun q => h ((t.mono q.le).conformable)
  omega

theorem regularParity (t : Valid G k v e) (h : ∀ x, G.degree x + 1 = k)
    {a : ℕ} (ha : a < k) : frequency v a % 2 = Fintype.card V % 2 := by
  obtain ⟨m,q⟩ := t.census a
  have c : ∀ x, a ∈ colorsAt G v e x := by
    intro x
    have u := Finset.eq_of_subset_of_card_le (t.subset x)
      (by rw [Finset.card_range,t.count,h])
    rw [u]
    exact Finset.mem_range.mpr ha
  simp only [c,not_true_eq_false,↓reduceIte,Finset.sum_const_zero] at q
  omega

end TotalColoringConjecture
