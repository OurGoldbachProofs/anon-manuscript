import CaccettaHaggkvistFlagAlgebraSystems.ChcIndOuterCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} [Fintype V] {A : V → V → Prop} {v s : V} {a i r : ℕ}

/-- Sum the disjoint two-layer lower bounds. -/
theorem count_layers (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hr : i+2*a ≤ r) (hc : Cap A (region A v i) a) :
    Cap A (region A v (i+2*(a-1))) 1 ∧
      2*(a-1) * (out A v).card + (region A v (i+2*(a-1))).card ≤ (region A v i).card := by
  induction a generalizing i with
  | zero => omega
  | succ a ih =>
    by_cases hz : a = 0
    · subst a
      simpa using hc
    have hnext : Cap A (region A v (i+2)) a := next_cap h hv hp hi ha hr hc
    have hc' : Cap A (region A v (i+2-2)) (a+1) := by simpa
    have hbound := shell_count h hv hp (i := i+2) (by omega) (by omega : 1 ≤ a)
      (by omega) hnext hc'
    obtain ⟨hc'',hb⟩ := ih (i := i+2) (by omega) (by omega) (by omega) hnext
    have he : i+2+2*(a-1) = i+2*(a+1-1) := by omega
    rw [he] at hc'' hb
    refine ⟨hc'',?_⟩
    have he' : 2*(a+1-1) = 2*(a-1) + 2 := by omega
    rw [he',Nat.add_mul]
    rw [he'] at hb
    rw [Nat.add_sub_cancel] at hbound
    omega

theorem first_cap (ha : alpha A ≤ a+1) (v : V) :
    Cap A (region A v 1) a := by
  have hc : Cap A Finset.univ (a+1) := fun s _ => (alpha_le_iff A).mp ha s
  exact hc.drop (Finset.subset_univ _) (Finset.mem_univ v)
    (fun _ h => region_gap h (le_refl _))

theorem outer_count (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (ha : 1 ≤ a) (hr : 2*a+1 ≤ r) (hc : alpha A ≤ a+1) :
    Cap A (region A v (2*a-1)) 1 ∧
      2*a * (out A v).card + (region A v (2*a-1)).card < Fintype.card V := by
  have h1 := first_cap hc v
  have h2 := initial_count h hv hp ha (by omega) h1
  obtain ⟨hh,hl⟩ := count_layers h hv hp (le_refl 1) ha (by omega) h1
  have he : 1+2*(a-1) = 2*a-1 := by omega
  rw [he] at hh hl
  refine ⟨hh,?_⟩
  have he' : 2*a = 2*(a-1)+2 := by omega
  rw [he',Nat.add_mul]
  have he'' : 2*(a-1)+2-1 = 2*a-1 := by omega
  rw [he'']
  omega

theorem avoids_first (h : ¬ Short A r) (hp : 0 < (out A s).card)
    (hs : s ∈ region A v i) (hd : ∀ c, A s c → Walk A c v i)
    (hr : i+3 ≤ r) : ∀ b ∈ out A v, CSS.gap A s b := by
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hp
  have ec := mem_out.mp hc
  intro b hb
  have eb := mem_out.mp hb
  exact ⟨fun eq => (mem_region.mp hs).1 (eq ▸ eb),
    fun e => first_far h eb (by omega : i+1 ≤ r) _ (le_refl _) (hd b e),
    fun e => shorten h ((((hd c ec).snoc eb).snoc e).snoc ec) (by omega) (by omega)⟩

theorem first_bound (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (ha : 1 ≤ a) (hr : 2*a+1 ≤ r) (hr' : 4 ≤ r) (hc : alpha A ≤ a+1) :
    Cap A (out A v) a := by
  have hu : Cap A Finset.univ (a+1) := fun s _ => (alpha_le_iff A).mp hc s
  obtain ⟨s,hs,_,hd⟩ := region_sink h hv hp (le_refl 1) ha (by omega) (first_cap hc v)
  exact hu.drop (Finset.subset_univ _) (Finset.mem_univ s)
    (avoids_first h (hp.trans_le (hv s)) hs hd hr')

theorem first_tournament [DecidableEq V] (h : ¬ Short A r)
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hr : i+2*a+1 ≤ r) (hc : Cap A (region A v i) a)
    (hu : Cap A (out A v ∪ region A v i) (a+1)) : Cap A (out A v) 1 := by
  induction a generalizing i with
  | zero => omega
  | succ a ih =>
    obtain ⟨s,hs,hsink,hd⟩ := region_sink h hv hp hi ha (by omega) hc
    have h1 := avoids_first h (hp.trans_le (hv s)) hs hd (by omega)
    have h2 := avoid_sink hd hsink (hp.trans_le (hv s)) (le_refl (i+2))
    have hnext : Cap A (out A v ∪ region A v (i+2)) (a+1) := by
      refine hu.drop (Finset.union_subset_union (Finset.Subset.refl _)
        (region_mono (by omega))) (Finset.mem_union_right _ hs) ?_
      intro x hx
      exact (Finset.mem_union.mp hx).elim (h1 x) (h2 x)
    by_cases hz : a = 0
    · subst a
      exact hnext.mono Finset.subset_union_left
    exact ih (i := i+2) (by omega) (by omega) (by omega) (next_cap h hv hp hi ha (by omega) hc)
      hnext

end Hompe

end Chc
