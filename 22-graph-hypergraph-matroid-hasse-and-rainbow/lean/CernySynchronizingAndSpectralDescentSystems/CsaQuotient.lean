import CernySynchronizingAndSpectralDescentSystems.CsaProjection
import CernySynchronizingAndSpectralDescentSystems.CsaConvolution
import CernySynchronizingAndSpectralDescentSystems.CsaApplications

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {P Q I L : Type} [Group P] [Fintype P] [DecidableEq P]
  [Fintype Q] [DecidableEq Q] [Fintype I] {A : DFA Q L} {D : ℕ}
  {p : ℕ} [Fact p.Prime]

omit [Fintype P] in
theorem block_sum (R : Routes A I D) (π : Q → P) (t : I → P)
    (hc : ∀ i x, π (act A (R.word i) x) = t i * π x)
    (S : Finset Q) (u : List L) (g : P) :
    (∑ i, if g * t i = 1 then ((pre A (u ++ R.word i) S).card : ℤ) else 0) =
    ∑ s ∈ S, ∑ x, if π (act A u x) = g * π s then (1 : ℤ) else 0 := by
  have ht (y : Q) :
      (∑ i, if g * t i = 1 then
        (if act A (R.word i) y ∈ S then (1 : ℤ) else 0) else 0) =
      ∑ s ∈ S, if π y = g * π s then (1 : ℤ) else 0 := by
    rw [← Finset.univ_inter S,← Finset.sum_ite_mem]
    apply Fintype.sum_equiv (Equiv.ofBijective _ (R.cover y))
    intro i
    have iff' : π y = g * π (act A (R.word i) y) ↔ g * t i = 1 := by
      rw [hc, ← mul_assoc]
      exact ⟨fun h => mul_right_cancel (h.symm.trans (one_mul _).symm),
        fun h => by rw [h,one_mul]⟩
    simp only [Equiv.ofBijective_apply, iff', Finset.univ_inter]
    split <;> split <;> rfl
  have preSum (i : I) : ((pre A (u ++ R.word i) S).card : ℤ) =
      ∑ x, if act A (R.word i) (act A u x) ∈ S then (1 : ℤ) else 0 := by
    simp only [pre,act_append,Finset.sum_boole]
  have heq (i : I) : (if g*t i = 1 then ((pre A (u ++ R.word i) S).card : ℤ) else 0) =
      ∑ x, if g*t i = 1 then (if act A (R.word i) (act A u x) ∈ S then (1 : ℤ) else 0) else 0 := by
    by_cases hi : g*t i = 1 <;> simp [hi,preSum]
  simp only [heq]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  exact Finset.sum_congr rfl fun x _ => ht (act A u x)

theorem quotient_extension [Nontrivial P] (hp : IsPGroup p P)
    (R : Routes A I D) (π : Q → P) (t : I → P) (hπ : Function.Surjective π)
    (hc : ∀ i x, π (act A (R.word i) x) = t i * π x)
    (h : IsSynchronizing A) (S : Finset Q) (hs : 0 < S.card) (hnd : ¬p ∣ S.card) :
    ExtendsIn A S (D + (Fintype.card Q - Fintype.card P) + 1) := by
  obtain ⟨u,hu,y,hy⟩ := short_imbalance hπ h
  obtain ⟨x,_⟩ := Finset.card_pos.mp hs
  by_contra hn
  apply hy
  apply integral_rigidity hp π S hnd
  intro g
  have rigid (w : List L) (hw : w.length ≤ u.length) (i : I) :
      (pre A (w ++ R.word i) S).card = S.card := by
    apply route_rigid R w S x _ i
    rintro ⟨v,hv,hg⟩
    exact hn ⟨v,by omega,hg⟩
  have hw := block_sum R π t hc S u g
  have he := block_sum R π t hc S [] g
  simp only [rigid u le_rfl] at hw
  simp only [rigid [] (Nat.zero_le _)] at he
  rw [show (∑ s ∈ S, balance π A u (g * π s)) =
      (∑ s ∈ S, ∑ x, if π (act A u x) = g * π s then (1 : ℤ) else 0) -
      ∑ s ∈ S, ∑ x, if π (act A [] x) = g * π s then (1 : ℤ) else 0 from
        by unfold balance; rw [Finset.sum_sub_distrib]; rfl,← hw, ← he, sub_self]

theorem quotient_bound [Nontrivial P] (hp : IsPGroup p P)
    (R : Routes A I D) (π : Q → P) (t : I → P) (hπ : Function.Surjective π)
    (hc : ∀ i x, π (act A (R.word i) x) = t i * π x)
    (hn : p ∣ Fintype.card Q) (hd : 2*D ≤ Fintype.card P)
    (h : IsSynchronizing A) : CernyBound A := by
  have hm := Fintype.one_lt_card (α := P)
  have hle := Fintype.card_le_of_surjective π hπ
  refine two_speed_bound h (by omega) D p (Fintype.card Q - Fintype.card P)
    (by omega) (by omega) (Fact.out : Nat.Prime p).two_le hn ?_ ?_
  · exact fun S hs hlt => route_extension R h S (by omega) hlt
  · exact fun S hs _ hnd => quotient_extension hp R π t hπ hc h S (by omega) hnd

theorem large_quotient [Nontrivial P] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {B : DFA G L} (hp : IsPGroup p P) (π : G →* P) (hπ : Function.Surjective π)
    (hd : 2*D ≤ Fintype.card P)
    (diam : ∀ g : G, ∃ w, List.length w ≤ D ∧ ∀ x, act B w x = g*x)
    (h : IsSynchronizing B) : CernyBound B := by
  obtain ⟨R,ev⟩ := group_routes diam
  have hn : p ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    apply dvd_trans _ (Subgroup.card_dvd_of_surjective hπ)
    exact hp.card_eq_or_dvd.resolve_left (ne_of_gt (Finite.one_lt_card_iff_nontrivial.mpr
      (inferInstance : Nontrivial P)))
  exact quotient_bound hp R π π hπ (by intro i x; rw [ev,map_mul]) hn hd h

end CernySynchronizingAndSpectralDescentSystems
