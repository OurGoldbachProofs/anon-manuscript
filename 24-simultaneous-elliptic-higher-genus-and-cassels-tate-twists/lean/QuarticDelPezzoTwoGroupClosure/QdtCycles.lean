module
public import QuarticDelPezzoTwoGroupClosure.QdtLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

def travel (p : Equiv.Perm (Fin 5)) (s : Five) (x : Fin 5) (n : ℕ) : Bit :=
  ∑ j ∈ Finset.range n, s ((p ^ j) x)

def evenCycles (p : Equiv.Perm (Fin 5)) (s : Five) : Prop :=
  ∀ x n, (p ^ n) x = x → travel p s x n = 0

theorem travel_add (p : Equiv.Perm (Fin 5)) (s : Five) (x : Fin 5) (n m : ℕ) :
    travel p s x (n+m) = travel p s x n + travel p s ((p^n) x) m := by
  unfold travel
  rw [Finset.sum_range_add]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by
    rw [add_comm n j,pow_add,Equiv.Perm.mul_apply])

theorem same_value {p : Equiv.Perm (Fin 5)} {s : Five} (h : evenCycles p s)
    (x : Fin 5) (n m : ℕ) (e : (p^n) x = (p^m) x) :
    travel p s x n = travel p s x m := by
  have aux : ∀ i j : ℕ, i ≤ j → (p^i) x = (p^j) x →
      travel p s x i = travel p s x j := by
    intro i j le eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    have cyc : (p^k) ((p^i) x) = (p^i) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add,add_comm k i]
      exact eq.symm
    rw [travel_add,h _ _ cyc,add_zero]
  rcases le_total n m with l|l
  · exact aux n m l e
  · exact (aux m n l e.symm).symm

def orbits (p : Equiv.Perm (Fin 5)) : Setoid (Fin 5) :=
  ⟨p.SameCycle,⟨Equiv.Perm.SameCycle.refl p,fun h => h.symm,
    fun h k => h.trans k⟩⟩

theorem cycle_test (p : Equiv.Perm (Fin 5)) (s : Five) :
    lineFixed p s ↔ evenCycles p s := by
  constructor
  · rintro ⟨u,_,hu⟩ x n eq
    have aux : ∀ j : ℕ, u ((p^j) x) = u x + travel p s x j := by
      intro j
      induction j with
      | zero => simp [travel]
      | succ j ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,hu,ih]
        simp only [travel,Finset.sum_range_succ,add_assoc]
    have q := aux n
    rw [eq] at q
    exact (add_left_cancel ((add_zero _).trans q)).symm
  · intro h
    classical
    let q := Quotient.mk (orbits p)
    let b : Fin 5 → Fin 5 := fun x => (q x).out
    have reach (x : Fin 5) : p.SameCycle (b x) x :=
      @Quotient.exact _ (orbits p) _ _ (Quotient.out_eq (q x))
    choose n hn using fun x => (reach x).exists_nat_pow_eq
    apply (even_fixed _ _).mpr
    refine ⟨fun x => travel p s (b x) (n x),?_⟩
    funext x
    have eq : q (p x) = q x := @Quotient.sound _ (orbits p) _ _
      (Equiv.Perm.SameCycle.refl p x).apply_left
    have bb : b (p x) = b x := congrArg Quotient.out eq
    have endpt : (p ^ n (p x)) (b x) = (p ^ (n x + 1)) (b x) := by
      rw [pow_succ',Equiv.Perm.mul_apply,hn,← bb,hn]
    change travel p s (b (p x)) (n (p x)) - travel p s (b x) (n x) = s x
    rw [bb,same_value h _ _ _ endpt]
    unfold travel
    rw [Finset.sum_range_succ,hn,add_sub_cancel_left]

theorem exact_local {H : Type} [AddCommGroup H] [Module Bit H]
    (p : Equiv.Perm (Fin 5)) (s : Five)
    (u : Five →ₗ[Bit] H) (ram : Submodule Bit H)
    (even : ∑ i, s i = 0)
    (quot : ∀ x, (∑ i, x i) = 0 → (u x = 0 ↔ x ∈ (difference p).range))
    (trans : Disjoint u.range ram) :
    u s ∈ ram ↔ evenCycles p s :=
  (unramified_test p s u ram even quot trans).trans (cycle_test p s)

end Qdt
