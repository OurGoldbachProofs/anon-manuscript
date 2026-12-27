import TotalColoringConjecture.TccDischarging

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

theorem Critical.four {L : Lists V 8} (h : Critical G L) {x : V} (dx : deg G x = 4) :
    3 ≤ deg (cutLow G 4) x := by
  classical
  let J := cutLow G 4
  have four : ∀ y, y ∈ nb (G \ J) x → G.Adj x y ∧ deg G y = 4 := by
    intro y a
    have q := memnb.mp a
    have p : deg G y ≤ 4 := by
      by_contra! u
      exact q.2 ⟨q.1,.inl ⟨dx.le,not_le.mpr u⟩⟩
    have t : ¬ deg G y < 4 := fun b => by
      have := h.sum q.1.symm (by omega)
      omega
    exact ⟨q.1,by omega⟩
  have b : deg (G \ J) x ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y a z c
    by_contra yz
    obtain ⟨p,u⟩ := four y a
    obtain ⟨q,w⟩ := four z c
    have r : (cut G y x).Adj x z := ⟨q,by simp [Pair,p.ne,Ne.symm yz]⟩
    exact h.fail (fourPath L p.symm q yz u dx w (h.smaller _ ((cut_lt r).trans (cut_lt p.symm))))
  have q := degDiff (G := G) (J := J) (fun _ _ t => t.1) x
  change 3 ≤ deg J x
  omega

noncomputable def spare (G : SimpleGraph V) (m : ℕ) (x : V) :=
  if m < deg G x then deg G x - outflow G m x else 0

noncomputable def weight8 (G : SimpleGraph V) (x : V) :=
  35 * mark (deg G x) + (if deg G x = 6 then 3 else 0) + spare G 4 x

noncomputable def weight7 (G : SimpleGraph V) (x : V) :=
  18 * mark (deg G x) + (if deg G x = 4 ∨ deg G x = 5 then 2 else 0) + (if 5 ≤ deg G x then spare G 3 x else 0)

def Profile (G : SimpleGraph V) (b : ℕ) (w : SimpleGraph V → V → ℕ) : Prop :=
  ∀ H ≤ G, (∃ x y, H.Adj x y) → b * (∑ x, deg H x) < ∑ x, w H x

theorem Critical.boundEight {L : Lists V 8} (h : Critical G L) :
    (∑ x, weight8 G x) ≤ 8 * ∑ x, deg G x := by
  obtain ⟨a,q⟩ := h.structureLow (r := 3) rfl (by decide)
  apply discharge (m := 4) (c := 4) a
  intro x
  obtain ⟨u,v,w⟩ := q x
  have d := h.degree x
  have b := cutBound G 4 x
  have e : deg G x = 3 → deg (cutLow G 4) x = 3 := by
    intro j
    rw [allAcross (by omega : deg G x ≤ 4) (fun y r => by
      have := h.sum r (by omega)
      omega),j]
  have f : deg G x = 4 → 3 ≤ deg (cutLow G 4) x := h.four
  unfold weight8 mark spare outflow inflow
  split_ifs <;> omega

theorem Critical.boundSeven {L : Lists V 7} (h : Critical G L) :
    (∑ x, weight7 G x) ≤ 5 * ∑ x, deg G x := by
  obtain ⟨a,q⟩ := h.structureLow (r := 2) rfl (by decide)
  apply discharge (m := 3) (c := 6) a
  intro x
  obtain ⟨u,v,w⟩ := q x
  have d := h.degree x
  have b := cutBound G 3 x
  have e : deg G x ≤ 3 → deg (cutLow G 3) x = deg G x := by
    intro j
    apply allAcross j
    intro y r
    have := h.sum r (by omega)
    omega
  have z : deg G x = 4 → deg (cutLow G 3) x = 0 := by
    intro g
    by_contra! j
    obtain ⟨y,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero j)
    have l := memnb.mp m
    have u : deg G y ≤ 3 := (l.2.resolve_left (fun t => by have := t.1; omega)).2
    have := h.sum l.1.symm (by omega)
    omega
  unfold weight7 mark spare outflow inflow
  split_ifs <;> omega

theorem profileLists {b : ℕ} {w : SimpleGraph V → V → ℕ} (d : ∀ x, deg G x ≤ 6)
    (p : Profile G b w) (hk : 0 < k)
    (bound : ∀ H : SimpleGraph V, ∀ L : Lists V k, Critical H L →
      (∑ x, w H x) ≤ b * ∑ x, deg H x) : Choosable G k := by
  intro L
  by_contra hn
  obtain ⟨H,a,t,u⟩ := minimalFailure (fun J => FromLists J L) hn
  by_cases e : ∃ x y, H.Adj x y
  · exact (p H a e).not_ge (bound H L ⟨fun x => (deg_mono a x).trans (d x),t,u⟩)
  push Not at e
  exact t (emptyLists e hk L)

theorem profileEight (d : ∀ x, deg G x ≤ 6) (p : Profile G 8 weight8) : Choosable G 8 :=
  profileLists d p (by decide) (fun _ _ h => h.boundEight)

theorem profileSeven (d : ∀ x, deg G x ≤ 6) (p : Profile G 5 weight7) : Choosable G 7 :=
  profileLists d p (by decide) (fun _ _ h => h.boundSeven)

theorem madEight (d : ∀ x, deg G x ≤ 6) (p : MadLess G 35 8) : Choosable G 8 := by
  apply profileEight d
  intro H a e
  apply lt_of_lt_of_le (p H a e)
  rw [orderOfSupport, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => by unfold weight8; omega

theorem madSeven (d : ∀ x, deg G x ≤ 6) (p : MadLess G 18 5) : Choosable G 7 := by
  apply profileSeven d
  intro H a e
  apply lt_of_lt_of_le (p H a e)
  rw [orderOfSupport, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => by unfold weight7; omega

theorem sparseTypeI [DecidableRel G.Adj] [Nonempty V] (h : G.maxDegree = 6)
    (p : Profile G 5 weight7) : Exact G 7 := by
  have d : ∀ x, deg G x ≤ 6 := fun x => by rw [deg_eq,← h]; exact G.degree_le_maxDegree x
  exact ⟨(profileSeven d p).total,fun _ t => by simpa [h] using t.lower⟩

theorem madThree (p : MadLess G 3 1) : Thin G 2 := by
  intro H h t
  by_contra! n
  have q : 3 * orderOfSupport H ≤ ∑ x, deg H x := by
    rw [orderOfSupport,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have := n x
    unfold mark
    split <;> omega
  have := p H h t
  omega

end TotalColoringConjecture
