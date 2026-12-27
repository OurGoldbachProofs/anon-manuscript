import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

def HasCycle (G : SimpleGraph V) (n : ℕ) : Prop :=
  3 ≤ n ∧ (SimpleGraph.cycleGraph n).IsContained G

def HasPowerOfTwoCycle (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasCycle G (2 ^ k)

def next (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem walkCriterion (h : 3 ≤ n) :
    HasCycle G n ↔ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n :=
  (and_iff_right h).trans (SimpleGraph.cycleGraph_isContained_iff h)

theorem next_add {m : ℕ} (i : Fin (m + 2)) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one]
  rfl

theorem next_injective (n : ℕ) : Function.Injective (@next n) := by
  match n with
  | 0 | 1 => exact Function.injective_of_subsingleton _
  | m + 2 =>
    intro i j h
    rw [next_add, next_add] at h
    exact add_right_cancel h

theorem cycleCriterion : HasCycle G n ↔
    3 ≤ n ∧ ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (next i)) := by
  unfold HasCycle
  apply and_congr_right
  intro hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  constructor
  · rintro ⟨c⟩
    refine ⟨c, c.injective, fun i => c.toHom.map_rel' ?_⟩
    rw [SimpleGraph.cycleGraph_adj, next_add]
    exact Or.inr (add_sub_cancel_left _ _)
  · rintro ⟨f, hi, ha⟩
    refine ⟨⟨f, ?_⟩, hi⟩
    intro i j hij
    simp only [next_add] at ha
    rcases SimpleGraph.cycleGraph_adj.mp hij with h | h
    · rw [sub_eq_iff_eq_add'.mp h]
      exact (ha j).symm
    · rw [sub_eq_iff_eq_add'.mp h]
      exact ha i

theorem cycleMono {H : SimpleGraph V} (h : H ≤ G) (hc : HasCycle H n) : HasCycle G n := by
  obtain ⟨hn, f, hi, ha⟩ := cycleCriterion.mp hc
  exact cycleCriterion.mpr ⟨hn, f, hi, fun i => h (ha i)⟩

theorem cycleFromList (x : V) (xs : List V) (len : (x :: xs).length = n)
    (hn : 3 ≤ n) (nd : (x :: xs).Nodup) (edges : ((x :: xs) ++ [x]).IsChain G.Adj) :
    HasCycle G n := by
  subst n
  refine cycleCriterion.mpr ⟨hn, _, List.nodup_iff_injective_get.mp nd, ?_⟩
  intro i
  have h := List.isChain_iff_getElem.mp edges i.val (by simpa using i.isLt)
  rw [List.getElem_append_left i.isLt] at h
  have hi := i.isLt
  by_cases hlt : i.val + 1 < (x :: xs).length
  · rw [List.getElem_append_left hlt] at h
    simpa only [List.get_eq_getElem, next, Nat.mod_eq_of_lt hlt] using h
  · have he : i.val + 1 = (x :: xs).length := by omega
    rw [List.getElem_append_right (by omega)] at h
    simpa [List.get_eq_getElem, next, he] using h

theorem square {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : HasCycle G 4 := by
  apply cycleFromList a [b,c,d] rfl (by simp)
  · simp [ab.ne, bc.ne, cd.ne, da.ne.symm, ac, bd]
  · simp [ab, bc, cd, da]

theorem shortPower (h : HasCycle G 4 ∨ HasCycle G 8 ∨ HasCycle G 16) : HasPowerOfTwoCycle G := by
  rcases h with h | h | h
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩
  · exact ⟨4, by decide, h⟩

theorem oneCommon (h : ¬ HasCycle G 4) {a b x y : V} (ab : a ≠ b)
    (ax : G.Adj a x) (bx : G.Adj b x) (ay : G.Adj a y) (by' : G.Adj b y) : x = y :=
  Classical.byContradiction fun hne => h (square ax bx.symm by' ay.symm ab hne)

theorem noTwoRoutes (h : ¬ HasCycle G 8) {a b c d e f g i : V}
    (nd : [a,b,c,d,e,f,g,i].Nodup)
    (p : [a,b,c,d,e].IsChain G.Adj) (q : [e,f,g,i,a].IsChain G.Adj) : False := by
  apply h
  apply cycleFromList a [b,c,d,e,f,g,i] rfl (by simp) nd
  simp only [List.isChain_cons_cons, List.cons_append, List.nil_append] at p q ⊢
  tauto

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.walkCriterion
#print axioms ErdosGyarfasPowerOfTwoCycles.next_add
#print axioms ErdosGyarfasPowerOfTwoCycles.next_injective
#print axioms ErdosGyarfasPowerOfTwoCycles.cycleCriterion
#print axioms ErdosGyarfasPowerOfTwoCycles.cycleMono
#print axioms ErdosGyarfasPowerOfTwoCycles.cycleFromList
#print axioms ErdosGyarfasPowerOfTwoCycles.square
#print axioms ErdosGyarfasPowerOfTwoCycles.shortPower
#print axioms ErdosGyarfasPowerOfTwoCycles.oneCommon
#print axioms ErdosGyarfasPowerOfTwoCycles.noTwoRoutes
