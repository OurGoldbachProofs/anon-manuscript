import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpMatching

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {M A : Type*} [Group M] [AddCommGroup A] {S : Finset M}

theorem cayStep {g : M} (h : g ∈ S) (hg : g ≠ 1) (x : M) :
    (SimpleGraph.mulCayley (S : Set M)).Adj x (x*g) := by
  rw [SimpleGraph.mulCayley_adj']
  exact ⟨fun he => hg (mul_left_cancel (he.symm.trans (mul_one x).symm)), g,h,Or.inl rfl⟩

theorem caySquare {g h : M} (mg : g ∈ S) (mh : h ∈ S) (ng : g ≠ 1) (nh : h ≠ 1)
    (ne : g ≠ h) (ni : g*h ≠ 1) (rel : g*h = h*g ∨ g*h*g = h) :
    HasCycle (SimpleGraph.mulCayley (S : Set M)) 4 := by
  have a := cayStep mg ng 1
  have b := cayStep mh nh 1
  rw [one_mul] at a b
  refine square a (cayStep mh nh g) ?_ b.symm ni.symm ne
  rcases rel with e | e
  · rw [e]
    exact (cayStep mg ng h).symm
  · have ht := cayStep mg ng (g*h)
    rw [e] at ht
    exact ht

theorem commutingTriple (h0 : 1 ∉ S) (size : 3 ≤ S.card)
    (comm : ∀ g ∈ S, ∀ h ∈ S, g*h = h*g) :
    HasCycle (SimpleGraph.mulCayley (S : Set M)) 4 := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp size
  have no (x : M) (hx : x ∈ S) : x ≠ 1 := fun e => h0 (e ▸ hx)
  by_cases e : a*b = 1
  · exact caySquare ha hc (no a ha) (no c hc) ac
      (fun h => bc (mul_left_cancel (e.trans h.symm))) (Or.inl (comm a ha c hc))
  · exact caySquare ha hb (no a ha) (no b hb) ab e (Or.inl (comm a ha b hb))

theorem orderFourStep {g : M} (hg : g ∈ S) (ho : orderOf g = 4) :
    HasCycle (SimpleGraph.mulCayley (S : Set M)) 4 := by
  have n : g ≠ 1 := by rintro rfl; simp at ho
  have n2 : g^2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have a := cayStep hg n 1
  have b := cayStep hg n g
  have c := cayStep hg n (g^2)
  have d := cayStep hg n (g^3)
  rw [one_mul] at a
  rw [← sq] at b
  rw [← pow_succ] at c d
  rw [show g^(3+1) = 1 by rw [← show orderOf g = 3+1 from ho, pow_orderOf_eq_one]] at d
  exact square a b c d n2.symm (fun e =>
    n2 (mul_right_cancel ((pow_succ g 2).symm.trans (e.symm.trans (one_mul g).symm))))

theorem dicyclic {n : ℕ} [NeZero n] (T : Finset (QuaternionGroup n))
    (h0 : 1 ∉ T) (size : 3 ≤ T.card) :
    HasCycle (SimpleGraph.mulCayley (T : Set (QuaternionGroup n))) 4 := by
  by_cases h : ∃ i, QuaternionGroup.xa i ∈ T
  · obtain ⟨i,hi⟩ := h
    exact orderFourStep hi (QuaternionGroup.orderOf_xa i)
  · apply commutingTriple h0 size
    rintro (a | a) ha (b | b) hb
    · simp [add_comm]
    · exact (h ⟨b,hb⟩).elim
    · exact (h ⟨a,ha⟩).elim
    · exact (h ⟨a,ha⟩).elim

theorem generalizedDihedral (r s : A → M) (ir : Function.Injective r)
    (is' : Function.Injective s) (disj : ∀ i j, r i ≠ s j)
    (cover : ∀ g : M, (∃ i, g = r i) ∨ (∃ i, g = s i))
    (rr : ∀ i j, r i * r j = r (i+j))
    (rs : ∀ i j, r i * s j = s (j-i))
    (sr : ∀ i j, s i * r j = s (i+j))
    (h0 : 1 ∉ S) (size : 3 ≤ S.card) :
    HasCycle (SimpleGraph.mulCayley (S : Set M)) 4 ∨
    HasCycle (SimpleGraph.mulCayley (S : Set M)) 8 ∨
    HasCycle (SimpleGraph.mulCayley (S : Set M)) 16 := by
  have nz (x : M) (hx : x ∈ S) : x ≠ 1 := fun e => h0 (e ▸ hx)
  by_cases hr : ∃ i, r i ∈ S
  · left
    obtain ⟨i,hi⟩ := hr
    by_cases hs : ∃ j, s j ∈ S
    · obtain ⟨j,hj⟩ := hs
      have e : r 0 = 1 := mul_left_cancel (by rw [rr, add_zero, mul_one] : r i * r 0 = r i * 1)
      refine caySquare hi hj (nz _ hi) (nz _ hj) (disj _ _) ?_ (Or.inr ?_)
      · rw [rs, ← e]
        exact (disj _ _).symm
      · rw [rs, sr, sub_add_cancel]
    · apply commutingTriple h0 size
      intro x hx y hy
      rcases cover x with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · rcases cover y with ⟨b,rfl⟩ | ⟨b,rfl⟩
        · rw [rr, rr, add_comm]
        · exact (hs ⟨b,hy⟩).elim
      · exact (hs ⟨a,hx⟩).elim
  have allS (x : M) (hx : x ∈ S) : ∃ i, x = s i :=
    (cover x).resolve_left (by rintro ⟨i,rfl⟩; exact hr ⟨i,hx⟩)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp size
  obtain ⟨i,rfl⟩ := allS x hx
  obtain ⟨j,rfl⟩ := allS y hy
  obtain ⟨k,rfl⟩ := allS z hz
  have step (u t : A) (hu : s u ∈ S) :
      (SimpleGraph.mulCayley (S : Set M)).Adj (r (-t)) (s (u+t)) := by
    simpa only [rs, sub_neg_eq_add] using cayStep hu (nz _ hu) (r (-t))
  refine threeMatchings (fun t => r (-t)) (fun t => s (i+t))
    (ir.comp neg_injective) (is'.comp (add_right_injective i))
    (fun _ _ => disj _ _) (j-i) (k-i)
    (sub_ne_zero.mpr (fun h => xy (congrArg s h.symm)))
    (sub_ne_zero.mpr (fun h => xz (congrArg s h.symm)))
    (fun h => yz (congrArg s (sub_left_inj.mp h))) (fun t => step i t hx) ?_ ?_
  · intro t
    rw [show i + (t + (j-i)) = j+t by abel]
    exact step j t hy
  · intro t
    rw [show i + (t + (k-i)) = k+t by abel]
    exact step k t hz

theorem dihedral {n : ℕ} (T : Finset (DihedralGroup n)) (h0 : 1 ∉ T) (size : 3 ≤ T.card) :
    HasCycle (SimpleGraph.mulCayley (T : Set (DihedralGroup n))) 4 ∨
    HasCycle (SimpleGraph.mulCayley (T : Set (DihedralGroup n))) 8 ∨
    HasCycle (SimpleGraph.mulCayley (T : Set (DihedralGroup n))) 16 :=
  generalizedDihedral DihedralGroup.r DihedralGroup.sr
    (fun _ _ => DihedralGroup.r.inj) (fun _ _ => DihedralGroup.sr.inj)
    (by intros; simp) (by rintro (i | i); exact Or.inl ⟨i,rfl⟩; exact Or.inr ⟨i,rfl⟩)
    DihedralGroup.r_mul_r DihedralGroup.r_mul_sr DihedralGroup.sr_mul_r h0 size

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.cayStep
#print axioms ErdosGyarfasPowerOfTwoCycles.caySquare
#print axioms ErdosGyarfasPowerOfTwoCycles.commutingTriple
#print axioms ErdosGyarfasPowerOfTwoCycles.orderFourStep
#print axioms ErdosGyarfasPowerOfTwoCycles.dicyclic
#print axioms ErdosGyarfasPowerOfTwoCycles.generalizedDihedral
#print axioms ErdosGyarfasPowerOfTwoCycles.dihedral
