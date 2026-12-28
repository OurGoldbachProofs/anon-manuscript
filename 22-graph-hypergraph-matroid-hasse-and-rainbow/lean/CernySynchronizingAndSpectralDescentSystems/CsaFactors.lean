import CernySynchronizingAndSpectralDescentSystems.CsaBelts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {P J L : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Group J] [Fintype J] [DecidableEq J] {A : DFA (Bool × P) L}

def projected (π : P →* J) (z : P → ℤ) (y : J) : ℤ :=
  ∑ g : P, if π g = y then z g else 0

omit [Fintype J] [DecidableEq P] in
theorem project_response (π : P →* J) (z : P → ℤ) (S : Finset (Bool × P))
    (hz : ∀ g, ∑ s ∈ S, z (g*s.2) = 0) (t : J) :
    ∑ s ∈ S, projected π z (t*π s.2) = 0 := by
  have changeVar (s : Bool × P) :
      projected π z (t*π s.2) = ∑ g, if π g = t then z (g*s.2) else 0 := by
    symm
    apply Fintype.sum_equiv (Equiv.mulRight s.2)
    intro g
    simp [map_mul]
  simp only [changeVar]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro g _
  by_cases h : π g = t <;> simp [h,hz]

theorem belt_factor_bound [Nontrivial J] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p J)
    (π : P →* J) (onto : Function.Surjective π) (h : IsSynchronizing A)
    (d a b : L) (hd : ∀ x, (A.step d x).1 = !x.1)
    (shift : ∀ g : P, ∃ w : List L, w.length < Fintype.card P ∧
      ∀ x, act A w x = (x.1,g*x.2))
    (nz : ∃ y, projected π (minor (rowDefect A a) (rowDefect A b)) y ≠ 0) :
    CernyBound A := by
  obtain ⟨R,ev⟩ := belt_routes d hd shift
  have hn : Fintype.card (Bool × P) = 2 * Fintype.card P := by simp [Fintype.card_prod]
  have div : p ∣ Fintype.card P := by
    rw [← Nat.card_eq_fintype_card]
    apply dvd_trans _ (Subgroup.card_dvd_of_surjective onto)
    exact hp.card_eq_or_dvd.resolve_left (ne_of_gt (Finite.one_lt_card_iff_nontrivial.mpr
      (inferInstance : Nontrivial J)))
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
  obtain ⟨y,hy⟩ := nz
  exact hy (integral_rigidity hp (fun s => π s.2) S hnd _
    (project_response π _ S (diagonal_vanish _ _ S (hz a) (hz b))) y)

theorem belt_quadratic (h : IsSynchronizing A)
    (d : L) (hd : ∀ x, (A.step d x).1 = !x.1)
    (shift : ∀ g : P, ∃ w : List L, w.length < Fintype.card P ∧
      ∀ x, act A w x = (x.1,g*x.2)) :
    resetLen A ≤ 1 + (3 * Fintype.card P - 1) * (2 * Fintype.card P - 2) := by
  obtain ⟨R,_⟩ := belt_routes d hd shift
  have hn : Fintype.card (Bool × P) = 2 * Fintype.card P := by simp [Fintype.card_prod]
  have hpos := Fintype.card_pos (α := P)
  obtain ⟨w,hw,hl⟩ := assemble h (by omega) (3 * Fintype.card P - 1) (by
    intro S hs hlt
    obtain ⟨v,hv,hg⟩ := route_extension R h S (by omega) hlt
    exact ⟨v,hg,le_trans (show v.length ≤ 3 * Fintype.card P - 1 by omega)
      (Nat.le_mul_of_pos_right _ (by omega))⟩)
  rw [hn] at hl
  exact (resetLen_le hw).trans hl

end CernySynchronizingAndSpectralDescentSystems
