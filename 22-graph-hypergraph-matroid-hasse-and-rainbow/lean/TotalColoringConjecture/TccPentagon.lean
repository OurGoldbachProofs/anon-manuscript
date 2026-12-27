import TotalColoringConjecture.TccPrism

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

abbrev Pentagon := Fin 5 × Bool

theorem rungAdj (i : Fin 5) (t : Bool) : (prism 5).Adj (i,t) (i,!t) :=
  .inr ⟨by change t ≠ !t; cases t <;> decide,rfl⟩

theorem railAdj (i : Fin 5) (t : Bool) : (prism 5).Adj (i,t) (i+1,t) :=
  .inl ⟨forward i,rfl⟩

theorem threeNeighbors (i : Fin 5) (t : Bool) (x : Pentagon)
    (h : (prism 5).Adj (i+1,!t) x) :
    x = (i+1,t) ∨ x = (i,!t) ∨ x = (i+1+1,!t) := by
  obtain ⟨j,u⟩ := x
  change ((SimpleGraph.cycleGraph 5).Adj (i+1) j ∧ (!t) = u) ∨ ((!t) ≠ u ∧ i+1 = j) at h
  rcases h with ⟨q,rfl⟩|⟨q,rfl⟩
  · rcases cyclicNeighbors q with a|a
    · exact .inr (.inr (by rw [a]))
    · exact .inr (.inl (by rw [add_right_cancel a]))
  exact .inl (by rw [(by decide : ∀ t u : Bool, (!t) ≠ u → u = t) t u q])

variable {v : Pentagon → ℕ} {e : Pentagon → Pentagon → ℕ} {a : ℕ}

theorem noThree (p : Valid (prism 5) 4 v e) (i : Fin 5) (r s t : Bool)
    (h : v (i,r) = a) (j : v (i+1,s) = a) (k : v (i+1+1,t) = a) : False := by
  classical
  have flip : ∀ x y : Bool, x ≠ y → x = !y := by decide
  have u := flip r s (fun q => p.vert (railAdj i r) (h.trans (by rw [q,j])))
  have w := flip t s (fun q => p.vert (railAdj (i+1) s) (j.trans (by rw [← q,k])))
  subst r t
  have b : v (i+1,!s) ≠ a := fun q => p.vert (rungAdj _ s) (j.trans q.symm)
  obtain ⟨x,m,n⟩ := p.full (x := (i+1,!s)) (by rw [← deg_eq]; exact congrArg Nat.succ (prismDegree (n := 2) _)) (by rw [← j]; exact p.vb _) b
  have z : v x = a := by
    rcases threeNeighbors i s x m with rfl|rfl|rfl <;> assumption
  exact p.inc m.symm (z.trans (n.symm.trans (p.sym m)))

def loadAt (v : Pentagon → ℕ) (a : ℕ) (i : Fin 5) :=
  (if v (i,true) = a then 1 else 0) + (if v (i,false) = a then 1 else 0)

theorem loadThree (p : Valid (prism 5) 4 v e) (i : Fin 5) :
    loadAt v a i + loadAt v a (i+1) + loadAt v a (i+1+1) ≤ 2 := by
  have one : ∀ j, loadAt v a j ≤ 1 := by
    intro j
    have q : v (j,true) ≠ v (j,false) := p.vert (rungAdj j true)
    unfold loadAt
    split_ifs <;> omega
  have get : ∀ j, 0 < loadAt v a j → ∃ r, v (j,r) = a := by
    intro j h
    unfold loadAt at h
    by_cases q : v (j,true) = a
    · exact ⟨true,q⟩
    exact ⟨false,by split_ifs at h <;> omega⟩
  by_contra! w
  have := one i
  have := one (i+1)
  have := one (i+1+1)
  obtain ⟨r,u⟩ := get i (by omega)
  obtain ⟨s,j⟩ := get (i+1) (by omega)
  obtain ⟨t,k⟩ := get (i+1+1) (by omega)
  exact noThree p i r s t u j k

theorem loadBound (p : Valid (prism 5) 4 v e) (ha : a < 4) : frequency v a ≤ 2 := by
  classical
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => loadThree (a := a) p i)
  have s : ∀ f : Fin 5 → ℕ, ∑ i, f (i+1) = ∑ i, f i :=
    fun f => Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,s (fun i => loadAt v a (i+1)),s (loadAt v a),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at q
  have z : frequency v a = ∑ i, loadAt v a i := by
    have l := Finset.sum_boole (R := ℕ) (fun x => v x = a) Finset.univ
    rw [Nat.cast_id,Fintype.sum_prod_type] at l
    rw [frequency,← l]
    exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool]; rfl
  have u := regularParity p (fun x => by rw [← deg_eq]; exact congrArg Nat.succ (prismDegree (n := 2) x)) ha
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at u
  omega

theorem pentagonBarrier : ¬ Total (prism 5) 4 := by
  rintro ⟨v,e,p⟩
  have q := Finset.sum_le_sum (s := Finset.range 4) (fun _ h => loadBound p (Finset.mem_range.mp h))
  have z : ∑ a ∈ Finset.range 4, frequency v a = 10 := by
    have b : ∀ a, frequency v a = ∑ x, if v x = a then 1 else 0 := by
      intro a
      rw [Finset.sum_boole,Nat.cast_id]
      rfl
    simp_rw [b]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq,p.vb]
  rw [z, Finset.sum_const, Finset.card_range,smul_eq_mul] at q
  omega

theorem prismExact {n : ℕ} (hn : 3 ≤ n) : Exact (prism n) (if n = 5 then 5 else 4) := by
  classical
  split
  · subst n
    refine ⟨subcubic (fun x => (prismDegree (n := 2) x).le),fun k t => ?_⟩
    have : ¬ k ≤ 4 := fun q => pentagonBarrier (t.mono q)
    omega
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  refine ⟨prismFour (by assumption),fun k t => ?_⟩
  have q := t.star (0,false)
  rw [← deg_eq] at q
  exact le_trans (congrArg Nat.succ (prismDegree (n := m) (0,false))).ge q

end TotalColoringConjecture
