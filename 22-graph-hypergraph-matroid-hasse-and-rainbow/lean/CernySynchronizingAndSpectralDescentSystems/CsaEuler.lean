import CernySynchronizingAndSpectralDescentSystems.CsaAscent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {Q L I : Type} [Fintype Q] [DecidableEq Q]

theorem average_rigid [Fintype I] (f : I → ℕ) (c : ℕ)
    (hm : ∑ i, f i = Fintype.card I * c)
    (hb : ∀ i, f i ≤ c) (i : I) : f i = c := by
  by_contra h
  have ht : ∑ j, f j < ∑ _j : I, c := Finset.sum_lt_sum (fun j _ => hb j)
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hb i) h⟩
  simp [hm] at ht

def Eulerian [Fintype L] (A : DFA Q L) : Prop :=
  ∀ S : Finset Q, ∑ a, (pre A [a] S).card = Fintype.card L * S.card

theorem eulerian_points [Fintype L] (A : DFA Q L)
    (h : ∀ y, ∑ a, (pre A [a] {y}).card = Fintype.card L) : Eulerian A := by
  intro S
  have hf (a : L) : (pre A [a] S).card = ∑ y ∈ S, (pre A [a] {y}).card := by
    simp only [pre, Finset.card_filter, Finset.mem_singleton]
    rw [Finset.sum_comm (s := S)]
    apply Finset.sum_congr rfl
    intro q _
    simp
  simp only [hf]
  rw [Finset.sum_comm]
  simp [h, Nat.mul_comm]

theorem eulerian_extension [Fintype L] {A : DFA Q L} (h : IsSynchronizing A)
    (he : Eulerian A) (S : Finset Q) (hs : 0 < S.card) (hlt : S.card < Fintype.card Q) :
    ExtendsIn A S (Fintype.card Q - 1) := by
  obtain ⟨w,hw,hne⟩ := short_change h S hs hlt
  by_contra hn
  apply hne
  clear hne
  induction w with
  | nil => rw [pre_nil]
  | cons a w ih =>
    have ih' := ih (by rw [List.length_cons] at hw; omega)
    have hb (b : L) : (pre A [b] (pre A w S)).card ≤ S.card := by
      apply Nat.le_of_not_lt
      intro hlt'
      apply hn
      refine ⟨[b] ++ w, hw, ?_⟩
      rw [pre_append]
      exact hlt'
    have hm := he (pre A w S)
    rw [ih'] at hm
    rw [show a :: w = [a] ++ w by rfl, pre_append]
    exact average_rigid (fun b => (pre A [b] (pre A w S)).card) S.card hm hb a

theorem kari [Fintype L] {A : DFA Q L} (h : IsSynchronizing A) (he : Eulerian A)
    (hn : 2 ≤ Fintype.card Q) :
    resetLen A ≤ 1 + (Fintype.card Q - 1) * (Fintype.card Q - 2) ∧ CernyBound A := by
  obtain ⟨w,hw,hl⟩ := assemble h hn (Fintype.card Q - 1) (by
    intro S hs hlt
    obtain ⟨v,hv,hg⟩ := eulerian_extension h he S (by omega) hlt
    exact ⟨v,hg,hv.trans (Nat.le_mul_of_pos_right _ (by omega))⟩)
  refine ⟨(resetLen_le hw).trans hl, bound_of_word hw (hl.trans ?_)⟩
  have eq : Fintype.card Q - 1 = Fintype.card Q - 2 + 1 := by omega
  rw [eq, Nat.pow_two, Nat.mul_add, Nat.mul_one]
  omega

theorem two_speed_bound {A : DFA Q L} (h : IsSynchronizing A) (hn : 2 ≤ Fintype.card Q)
    (D d E : ℕ) (hd : 2*D + E ≤ Fintype.card Q) (he : E + 2 ≤ Fintype.card Q) (hd' : 2 ≤ d) (divN : d ∣ Fintype.card Q)
    (slow : ∀ S : Finset Q, 2 ≤ S.card → S.card < Fintype.card Q →
      ExtendsIn A S (Fintype.card Q - 1 + D))
    (fast : ∀ S : Finset Q, 2 ≤ S.card → S.card < Fintype.card Q → (¬d ∣ S.card) →
      ExtendsIn A S (D+E+1)) : CernyBound A := by
  let n := Fintype.card Q
  obtain ⟨w,hw,hl⟩ := assemble h hn n (by
    intro S hs hlt
    by_cases ho : ¬d ∣ S.card
    · obtain ⟨v,hv,hg⟩ := fast S hs hlt ho
      refine ⟨v,hg,le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))⟩
      unfold n
      omega
    obtain ⟨u,hu,hg⟩ := slow S hs hlt
    by_cases hj : S.card + 2 ≤ (pre A u S).card
    · refine ⟨u,hg,le_trans ?_ (Nat.mul_le_mul_left n
        (show 2 ≤ (pre A u S).card - S.card by omega))⟩
      unfold n
      omega
    have heq : (pre A u S).card = S.card + 1 := by omega
    have hnd : ¬d ∣ (pre A u S).card := by
      rw [heq, ← Nat.dvd_add_iff_right (not_not.mp ho), Nat.dvd_one]
      omega
    have hvlt : (pre A u S).card < Fintype.card Q := by
      have ht := Finset.card_le_univ (pre A u S)
      exact lt_of_le_of_ne ht (fun eq => hnd (eq.symm ▸ divN))
    obtain ⟨v,hv,hi⟩ := fast (pre A u S) (by omega) hvlt hnd
    refine ⟨v ++ u, by rw [pre_append]; omega, ?_⟩
    rw [pre_append, List.length_append]
    apply le_trans _ (Nat.mul_le_mul_left n
      (show 2 ≤ (pre A v (pre A u S)).card - S.card by omega))
    unfold n
    omega)
  apply bound_of_word hw
  refine hl.trans ?_
  change 1 + n * (n-2) ≤ (n-1)^2
  have hn' : n = n-2+2 := by unfold n; omega
  have hh : n-1 = n-2+1 := by omega
  rw [hh]
  conv_lhs => rhs; lhs; rw [hn']
  exact le_of_eq (by ring)

theorem paired_bound {A : DFA Q L} (h : IsSynchronizing A) (hn : 2 ≤ Fintype.card Q)
    (D d : ℕ) (hd : 2*D ≤ Fintype.card Q) (hd' : 2 ≤ d) (divN : d ∣ Fintype.card Q)
    (slow : ∀ S : Finset Q, 2 ≤ S.card → S.card < Fintype.card Q →
      ExtendsIn A S (Fintype.card Q - 1 + D))
    (fast : ∀ S : Finset Q, 2 ≤ S.card → S.card < Fintype.card Q → (¬d ∣ S.card) →
      ExtendsIn A S (D+1)) : CernyBound A := by
  exact two_speed_bound h hn D d 0 hd hn hd' divN slow fast

end CernySynchronizingAndSpectralDescentSystems
