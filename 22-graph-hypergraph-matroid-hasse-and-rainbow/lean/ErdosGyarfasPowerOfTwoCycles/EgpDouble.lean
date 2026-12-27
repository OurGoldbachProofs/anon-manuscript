import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpMinimal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} {n : ℕ} (G : SimpleGraph V) (s : Finset V)

noncomputable def ports : Finset V → Finset V := by
  classical
  exact fun t => t.filter (fun x => (nbr G s x).card = 2)

noncomputable def link : SimpleGraph V := by
  classical
  exact {
  Adj := fun x y => x ≠ y ∧ x ∈ s ∧ y ∈ s ∧ ∃ a, a ∉ s ∧ nbr G s a = {x,y}
  symm := ⟨by
    rintro x y ⟨h,hx,hy,a,ha,e⟩
    exact ⟨h.symm,hy,hx,a,ha,e.trans (Finset.pair_comm _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩ }

theorem nextMove (hn : 3 ≤ n) (i : Fin n) : i ≠ next i ∧ i ≠ next (next i) := by
  have h (j : Fin n) : (next j).val = if j.val+1 < n then j.val+1 else 0 := by
    change (j.val+1)%n = _
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [show j.val + 1 = n by omega, Nat.mod_self]
  have a := h i
  have b := h (next i)
  constructor <;> intro he <;> have := congrArg Fin.val he <;> split_ifs at * <;> omega

def weave (f g : Fin n → V) (i : Fin (n*2)) : V :=
  let j : Fin n := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then f j else g j

theorem doubled (hn : 3 ≤ n) (f g : Fin n → V)
    (hi : Function.Injective f) (hj : Function.Injective g) (hd : ∀ x y, f x ≠ g y)
    (p : ∀ i, G.Adj (f i) (g i)) (q : ∀ i, G.Adj (g i) (f (next i))) :
    HasCycle G (n*2) := by
  refine cycleCriterion.mpr ⟨by omega, weave f g, ?_, ?_⟩
  · intro i j e
    unfold weave at e
    dsimp only at e
    apply Fin.ext
    split_ifs at e
    · have h := congrArg Fin.val (hi e)
      dsimp only at h
      omega
    · exact (hd _ _ e).elim
    · exact (hd _ _ e.symm).elim
    · have h := congrArg Fin.val (hj e)
      dsimp only at h
      omega
  · intro i
    let j : Fin n := ⟨i.val / 2, by omega⟩
    have u : (next i).val = if i.val + 1 < n*2 then i.val + 1 else 0 := by
      change (i.val+1) % (n*2) = _
      split
      · exact Nat.mod_eq_of_lt ‹_›
      · rw [show i.val + 1 = n*2 by omega, Nat.mod_self]
    have v : (next j).val = if j.val + 1 < n then j.val+1 else 0 := by
      change (j.val+1) % n = _
      split
      · exact Nat.mod_eq_of_lt ‹_›
      · rw [show j.val + 1 = n by omega, Nat.mod_self]
    unfold weave
    dsimp only
    by_cases e : i.val % 2 = 0
    · rw [ite_eq_left e,ite_eq_right (show (next i).val % 2 ≠ 0 by split_ifs at u <;> omega)]
      have he : (⟨(next i).val / 2, by omega⟩ : Fin n) = j := by
        apply Fin.ext
        change (next i).val / 2 = i.val / 2
        split_ifs at u <;> omega
      rw [he]
      exact p j
    · rw [ite_eq_right e,ite_eq_left (show (next i).val % 2 = 0 by split_ifs at u <;> omega)]
      have he : (⟨(next i).val / 2, by omega⟩ : Fin n) = next j := by
        apply Fin.ext
        change (next i).val / 2 = (next j).val
        have hjv : j.val = i.val / 2 := rfl
        split_ifs at u v <;> omega
      rw [he]
      exact q j

theorem linkLift (hc : HasCycle (link G s) n) : HasCycle G (n*2) := by
  classical
  obtain ⟨hn,f,hi,ha⟩ := cycleCriterion.mp hc
  choose g hg he using (fun i => (ha i).2.2.2)
  have adj (i : Fin n) : G.Adj (g i) (f i) ∧ G.Adj (g i) (f (next i)) := by
    constructor
    · exact ((memNbr _ _ _ _).mp (show f i ∈ nbr G s (g i) by rw [he]; simp)).2
    · exact ((memNbr _ _ _ _).mp (show f (next i) ∈ nbr G s (g i) by rw [he]; simp)).2
  refine doubled G hn f g hi ?_ ?_ (fun i => (adj i).1.symm) (fun i => (adj i).2)
  · intro i j e
    have eq : ({f i,f (next i)} : Finset V) = {f j,f (next j)} := by rw [← he,← he,e]
    have a : f i ∈ ({f j,f (next j)} : Finset V) := by rw [← eq]; simp
    have b : f (next i) ∈ ({f j,f (next j)} : Finset V) := by rw [← eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hi.eq_iff] at a b
    rcases a with h | h
    · exact h
    rcases b with h' | h'
    · exact ((nextMove hn j).2 (h'.symm.trans (congrArg next h))).elim
    · exact next_injective _ h'
  · intro i j e
    exact hg j (e ▸ (ha i).2.1)

theorem linkBad (bad : ¬ HasPowerOfTwoCycle G) : ¬ HasPowerOfTwoCycle (link G s) := by
  rintro ⟨k,hk,c⟩
  exact bad ⟨k+1,by omega,by rw [pow_succ]; exact linkLift G s c⟩

theorem linkCount (t : Finset V) (hd : Disjoint t s) (bad : ¬ HasCycle G 4) :
    2 * (ports G s t).card ≤ volume (link G s) s s := by
  classical
  have h := volMin G (ports G s t) s 2 (by
    intro x hx
    exact (Finset.mem_filter.mp hx).2.ge)
  rw [exchange] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro x hx
  have pick (a : V) (ha : a ∈ nbr G (ports G s t) x) :
      ∃ y ∈ nbr (link G s) s x, G.Adj y a := by
    obtain ⟨hu,he⟩ := (memNbr _ _ _ _).mp ha
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp hu
    obtain ⟨u,v,ne,e⟩ := Finset.card_eq_two.mp hc
    have hh : x ∈ nbr G s a := (memNbr _ _ _ _).mpr ⟨hx,he.symm⟩
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hh
    have ns := Finset.disjoint_left.mp hd ht
    have hu' := (memNbr G s a u).mp (by rw [e]; simp)
    have hv' := (memNbr G s a v).mp (by rw [e]; simp)
    rcases hh with rfl | rfl
    · exact ⟨v,(memNbr _ _ _ _).mpr ⟨hv'.1,ne,hx,hv'.1,a,ns,e⟩,hv'.2.symm⟩
    · exact ⟨u,(memNbr _ _ _ _).mpr
        ⟨hu'.1,ne.symm,hx,hu'.1,a,ns,e.trans (Finset.pair_comm _ _)⟩,hu'.2.symm⟩
  let : Nonempty V := ⟨x⟩
  choose! f hf he using pick
  apply Finset.card_le_card_of_injOn f (fun a ha => hf a ha)
  intro a ha b hb eq
  have hne := ((memNbr _ _ _ _).mp (hf a ha)).2.1
  exact oneCommon bad hne ((memNbr _ _ _ _).mp ha).2 (he a ha)
    ((memNbr _ _ _ _).mp hb).2 (eq.symm ▸ he b hb)

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.nextMove
#print axioms ErdosGyarfasPowerOfTwoCycles.doubled
#print axioms ErdosGyarfasPowerOfTwoCycles.linkLift
#print axioms ErdosGyarfasPowerOfTwoCycles.linkBad
#print axioms ErdosGyarfasPowerOfTwoCycles.linkCount
