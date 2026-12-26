import TwistCompatibility.Genus2.MumfordV6.Center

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

theorem independent_rows {L : Submodule F Five} {u v x y : Five}
    (hu : u ∈ L) (hv : v ∈ L) (hx : x ∈ L) (hy : y ∈ L)
    (lin : ∀ i j k l : F, i • u + j • v + k • x + l • y = 0 →
      i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) : 4 ≤ finrank F L := by
  let B : Fin 4 → L := ![⟨u,hu⟩,⟨v,hv⟩,⟨x,hx⟩,⟨y,hy⟩]
  have hh : LinearIndependent F B := by
    rw [Fintype.linearIndependent_iff]
    intro g h
    have he := congrArg (fun a : L => a.val) h
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc] at he
    obtain ⟨h₀,h₁,h₂,h₃⟩ := lin (g 0) (g 1) (g 2) (g 3) he
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    exact h₃
  simpa using hh.fintype_card_le_finrank

theorem across {i j l : F} {u a b t : SC}
    (hx : i • u + j • a + l • t = 0) (hy : i • u + j • b + l • t = 0)
    (ha : a = b → u.1 = 0 ∧ a.1 = 1+t.1) :
    (j = 0 ∨ a = b) ∧ (a = b → j*(1+t.1)+l*t.1 = 0) := by
  have hv : j • (a+b) = 0 := by
    have he := add_left_cancel (add_right_cancel (hx.trans hy.symm))
    rw [smul_add,he,twice]
  refine ⟨(smul_eq_zero.mp hv).imp_right CharTwo.add_eq_zero.mp,fun h => ?_⟩
  have hu : i * u.1 + j * a.1 + l * t.1 = 0 := congrArg Prod.fst hx
  rwa [(ha h).1,(ha h).2,mul_zero,zero_add] at hu

theorem four_blocks {L : Submodule F Five} {u v a b c e t w f g : SC}
    (hu : ![u,u,0,0,0] ∈ L) (hv : ![0,0,v,v,0] ∈ L)
    (hx : ![a,b,t,t,f] ∈ L) (hy : ![w,w,c,e,g] ∈ L)
    (hu' : u ≠ 0) (hv' : v ≠ 0) (ht : t.1 = w.1)
    (hc : t.1 = 1 → (a = b ↔ c = e))
    (ha : a = b → u.1 = 0 ∧ a.1 = 1+t.1) (hb : c = e → v.1 = 0 ∧ c.1 = 1+w.1) :
    4 ≤ finrank F L := by
  apply independent_rows hu hv hx hy
  intro i j k l h
  have h₀ : i • u + j • (0:SC) + k • a + l • w = 0 := congrFun h 0
  have h₁ : i • u + j • (0:SC) + k • b + l • w = 0 := congrFun h 1
  have h₂ : i • (0:SC) + j • v + k • t + l • c = 0 := congrFun h 2
  have h₃ : i • (0:SC) + j • v + k • t + l • e = 0 := congrFun h 3
  rw [smul_zero,add_zero] at h₀ h₁
  rw [smul_zero,zero_add,add_right_comm] at h₂ h₃
  obtain ⟨h₄,h₅⟩ := across h₀ h₁ (by rwa [← ht])
  obtain ⟨h₆,h₇⟩ := across h₂ h₃ (by rwa [ht])
  rw [← ht] at h₅
  have hz : k = 0 ∧ l = 0 := by
    rcases (show ∀ t : F, t = 0 ∨ t = 1 by decide) t.1 with h'|h'
    · simp [h'] at h₅ h₇
      exact ⟨h₄.elim id h₅,h₆.elim id h₇⟩
    simp [h',CharTwo.add_self_eq_zero] at h₅ h₇
    exact ⟨h₄.elim id (h₇ ∘ (hc h').mp),h₆.elim id (h₅ ∘ (hc h').mpr)⟩
  rw [hz.1,hz.2,zero_smul,zero_smul,add_zero,add_zero] at h₀ h₂
  exact ⟨(smul_eq_zero.mp h₀).resolve_right hu',(smul_eq_zero.mp h₂).resolve_right hv',hz⟩

end TwistCompatibility.Genus2.MumfordV6.Tree
