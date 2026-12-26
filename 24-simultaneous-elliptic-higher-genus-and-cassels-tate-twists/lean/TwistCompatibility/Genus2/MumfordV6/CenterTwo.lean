import TwistCompatibility.Genus2.MumfordV6.CenterBasis
import TwistCompatibility.Genus2.MumfordV6.PairDiskWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
open scoped Classical
local notation "F" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]}

theorem side_pair (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : ‖r 0-r 1‖ < ‖r 0-r 2‖) (h' : ‖r 2-r 3‖ < ‖r 0-r 2‖)
    (h₃ : ‖r 0-r 3‖ = ‖r 0-r 2‖) (h₄ : ‖r 0-r 2‖ ≤ ‖r 0-r 4‖) :
    ∃ u a b : SC, u ≠ 0 ∧ ![u,u,0,0,0] ∈ image r d ∧
      ![a,b,far r d 2,far r d 2,far r d 4] ∈ image r d ∧
      a+b = far r d 4 ∧ (a = b → u.1 = 0 ∧ a.1 = 1+(far r d 2).1) := by
  have hm (j : Fin 5) (hj : 2 ≤ j.val) : ‖r 0-r 2‖ ≤ ‖r 0-r j‖ := by
    rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl
    · exact le_rfl
    · exact h₃.ge
    exact h₄
  have hs (j : Fin 5) (hj : 2 ≤ j.val) := h.trans_le (hm j hj)
  have ht : far r d 3 = far r d 2 := by
    have he := dominates hp (x := r 0-r 2) (y := r 3-r 2) (by rwa [norm_sub_rev])
    rw [sub_sub_sub_cancel_right] at he
    exact congrArg (cl d + ·) he
  have hf : back r d = far r d 4 := by rw [back,ht,twice,zero_add]
  obtain ⟨u,hu,hv,hz⟩ := pair_unit hp hr hd hs
  by_cases hb : back r d = 0
  · obtain ⟨a,ha,hw⟩ := pair_odd hp hr hd hs hb 2 (by decide) hm
    rw [ht] at hw
    exact ⟨u,a,a,hu,hz,hw,(twice _).trans (hb.symm.trans hf),fun _ => ⟨hv hb,ha⟩⟩
  obtain ⟨a,b,hab,hw⟩ := pair_root hp hr hd hs
  rw [ht] at hw
  exact ⟨u,a,b,hu,hz,hw,hab.trans hf,fun e =>
    (hb (hab.symm.trans (CharTwo.add_eq_zero.mpr e))).elim⟩

def exchange : Equiv.Perm (Fin 5) :=
  ⟨![2,3,0,1,4], ![2,3,0,1,4], by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

theorem exchange_row {a b c e f : SC} (h : ![a,b,c,e,f] ∈ image (r ∘ exchange) d) :
    ![c,e,a,b,f] ∈ image r d := by
  have he : ![a,b,c,e,f] ∘ exchange.symm = ![c,e,a,b,f] := by
    funext i
    fin_cases i <;> rfl
  exact he ▸ perm_mem exchange h

theorem two (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (h : Two r) :
    4 ≤ finrank F (image r d) := by
  obtain ⟨R,S,hRS,h₁,h₂,h₃,h₄⟩ := h
  have ht : ‖r 0-r 2‖ = R := h₃ 0 2 (by decide) (by decide) (by decide)
  have ht' : ‖r 2-r 0‖ = R := (norm_sub_rev _ _).trans ht
  have he : ‖r 2-r 1‖ = R :=
    (norm_sub_rev _ _).trans (h₃ 1 2 (by decide) (by decide) (by decide))
  have hw : ‖r 0-r 3‖ = R := h₃ 0 3 (by decide) (by decide) (by decide)
  have hl : ‖r 0-r 2‖ ≤ ‖r 0-r 4‖ := by rw [ht,h₄ 0 (by decide)]; exact hRS
  have hm : ‖r 2-r 0‖ ≤ ‖r 2-r 4‖ := by rw [ht',h₄ 2 (by decide)]; exact hRS
  obtain ⟨u,a,b,hu,hu',hx,hab,ha⟩ :=
    side_pair hp hr hd (h₁.trans_eq ht.symm) (h₂.trans_eq ht.symm) (hw.trans ht.symm) hl
  let s := r ∘ exchange
  obtain ⟨v,c,e,hv,hv',hy,hce,hb⟩ :=
    side_pair (r := s) hp (hr.comp exchange.injective) hd
      (h₂.trans_eq ht'.symm) (h₁.trans_eq ht'.symm) (he.trans ht'.symm) hm
  have hf : (far r d 2).1 = (far s d 2).1 := congrArg ((cl d).1 + ·) (parity_same (norm_sub_rev _ _))
  apply four_blocks hu' (exchange_row hv') hx (exchange_row hy) hu hv hf _ ha hb
  intro hz
  rw [show a = b ↔ a+b = 0 from CharTwo.add_eq_zero.symm,
    show c = e ↔ c+e = 0 from CharTwo.add_eq_zero.symm,hab,hce]
  rcases hRS.eq_or_lt with heq|hlt
  · have hu₁ : (far r d 4).1 = 1 :=
      (congrArg ((cl d).1 + ·) (parity_same ((h₄ 0 (by decide)).trans
        (heq.symm.trans ht.symm)))).trans hz
    have hv₁ : (far s d 4).1 = 1 :=
      (congrArg ((cl d).1 + ·) (parity_same ((h₄ 2 (by decide)).trans
        (heq.symm.trans ht.symm)))).trans hz
    have hh (z : SC) (hh' : z.1 = 1) : z ≠ 0 := by
      rintro rfl
      exact zero_ne_one hh'
    exact iff_of_false (hh _ hu₁) (hh _ hv₁)
  have ht₄ : ‖r 0-r 2‖ < ‖r 0-r 4‖ := by rw [ht,h₄ 0 (by decide)]; exact hlt
  have hsq := dominates hp ht₄
  rw [sub_sub_sub_cancel_left] at hsq
  change cl d + cl (r 0-r 4) = 0 ↔ cl d + cl (r 2-r 4) = 0
  rw [hsq]

end TwistCompatibility.Genus2.MumfordV6.Tree
