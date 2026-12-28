import CernySynchronizingAndSpectralDescentSystems.CsaDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {P L : Type} [CommGroup P] [Fintype P] [DecidableEq P]
    {A : DFA (Bool × P) L}

theorem belt_routes (d : L) (hd : ∀ x, (A.step d x).1 = !x.1)
    (shift : ∀ g : P, ∃ w : List L, w.length < Fintype.card P ∧
      ∀ x, act A w x = (x.1,g*x.2)) :
    ∃ R : Routes A (Bool × P) (Fintype.card P),
      ∀ g x, act A (R.word (false,g)) x = (x.1,g*x.2) := by
  choose u hu he using shift
  let v : P → List L := fun g => if g = 1 then [] else u g
  have eval (g : P) (x : Bool × P) : act A (v g) x = (x.1,g*x.2) := by
    unfold v
    split
    · subst g; simp [act]
    · exact he _ _
  have short (g : P) : (v g).length < Fintype.card P := by
    unfold v
    split
    · exact Fintype.card_pos
    · exact hu _
  let W : Bool × P → List L := fun z => if z.1 then d :: v z.2 else v z.2
  have inject (x : Bool × P) : Function.Injective (fun i => act A (W i) x) := by
    rintro ⟨i,g⟩ ⟨j,h⟩ hh
    cases i <;> cases j <;> simp [W,act_cons,eval,hd] at hh ⊢
    all_goals assumption
  let R : Routes A (Bool × P) (Fintype.card P) := {
    word := W
    idle := ⟨(false,1),by simp [W,v]⟩
    short := fun z => by
      unfold W
      split
      · exact short z.2
      · exact (short _).le
    cover := fun x => Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨inject x,rfl⟩ }
  exact ⟨R,eval⟩

variable [Nontrivial P] {p : ℕ} [Fact p.Prime]

theorem belt_determinant_bound (hp : IsPGroup p P) (h : IsSynchronizing A)
    (d a b : L) (hd : ∀ x, (A.step d x).1 = !x.1)
    (shift : ∀ g : P, ∃ w : List L, w.length < Fintype.card P ∧
      ∀ x, act A w x = (x.1,g*x.2))
    (nz : ∃ y, minor (rowDefect A a) (rowDefect A b) y ≠ 0) :
    CernyBound A := by
  obtain ⟨R,ev⟩ := belt_routes d hd shift
  have hn : Fintype.card (Bool × P) = 2 * Fintype.card P := by simp [Fintype.card_prod]
  have div : p ∣ Fintype.card P := by
    rw [← Nat.card_eq_fintype_card]
    exact hp.card_eq_or_dvd.resolve_left (ne_of_gt (Finite.one_lt_card_iff_nontrivial.mpr
      (inferInstance : Nontrivial P)))
  have hpos := Fintype.card_pos (α := P)
  refine paired_bound h (by omega) (Fintype.card P) p hn.ge
    (Fact.out : Nat.Prime p).two_le (hn.symm ▸ dvd_mul_of_dvd_right div 2) ?_ ?_
  · exact fun S hs hlt => route_extension R h S (by omega) hlt
  intro S hs _ hnd
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  by_contra he
  have hz (c : L) (g : P) : ∑ s ∈ S, rowDefect A c s.1 (g*s.2) = 0 := by
    apply count_shifts A c S (R.word (false,g⁻¹)) g (ev _)
    apply route_rigid R [c] S x _ (false,g⁻¹)
    simpa [Nat.add_comm] using he
  exact hnd (determinant_test hp _ _ nz S (hz a) (hz b))

theorem two_cycle_minor (hp : IsPGroup p P) (h : IsSynchronizing A)
    (r d a b : L) (z : P) (hr : ∀ x, A.step r x = (x.1,z*x.2))
    (full : ∀ g, ∃ i : ℕ, i < Fintype.card P ∧ z^i = g)
    (hd : ∀ x, (A.step d x).1 = !x.1)
    (nz : ∃ y, minor (rowDefect A a) (rowDefect A b) y ≠ 0) : CernyBound A := by
  refine belt_determinant_bound hp h d a b hd ?_ nz
  intro g
  obtain ⟨i,hi,rfl⟩ := full g
  refine ⟨List.replicate i r,by simpa using hi,?_⟩
  clear hi
  induction i with
  | zero => intro x; simp [act]
  | succ i ih =>
    intro x
    rw [List.replicate_succ,act_cons,ih,hr,pow_succ,mul_assoc]

end CernySynchronizingAndSpectralDescentSystems
