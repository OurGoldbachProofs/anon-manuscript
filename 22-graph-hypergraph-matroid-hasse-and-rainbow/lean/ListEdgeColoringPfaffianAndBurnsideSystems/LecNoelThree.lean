import ListEdgeColoringPfaffianAndBurnsideSystems.LecNoelPair
import ListEdgeColoringPfaffianAndBurnsideSystems.LecNoelBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Noel



variable {C : Type}

theorem triangle (S : Option Bool → Finset C) (hs : ∀ b, (S b).card = 3)
    {x y : C} (h : x = y ∨ x ∉ S (some true) ∨ y ∉ S (some true)) :
    ∃ c : Option Bool → C, (∀ b, c b ∈ S b) ∧ Function.Injective c ∧
      ∀ b, b ≠ none → c b ≠ x ∧ c b ≠ y := by
  obtain ⟨u, hu, ux, uy⟩ := avoid_pair (hs (some false)).ge x y
  have hv : ∃ v ∈ S (some true), v ≠ x ∧ v ≠ y ∧ v ≠ u := by
    rcases h with rfl | hx | hy
    · obtain ⟨v, hv, vx, vu⟩ := avoid_pair (hs (some true)).ge x u
      exact ⟨v, hv, vx, vx, vu⟩
    · obtain ⟨v, hv, vy, vu⟩ := avoid_pair (hs (some true)).ge y u
      exact ⟨v, hv, fun e => hx (e ▸ hv), vy, vu⟩
    obtain ⟨v, hv, vx, vu⟩ := avoid_pair (hs (some true)).ge x u
    exact ⟨v, hv, vx, fun e => hy (e ▸ hv), vu⟩
  obtain ⟨v, hv', vx, vy, vu⟩ := hv
  obtain ⟨w, hw, wu, wv⟩ := avoid_pair (hs none).ge u v
  let c : Option Bool → C
    | none => w
    | some false => u
    | some true => v
  refine ⟨c, ?_, ?_, ?_⟩
  · rintro (_ | (_ | _))
    · exact hw
    · exact hu
    exact hv'
  · rintro (_ | (_ | _)) (_ | (_ | _)) h <;> simp [c] at h ⊢ <;> grind
  rintro (_ | (_ | _)) hb
  · exact (hb rfl).elim
  · exact ⟨ux, uy⟩
  exact ⟨vx, vy⟩

theorem three_exact (L : Vertex → Finset C) (hl : ∀ v, (L v).card = 3) :
    ∃ c : Vertex → C, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v → c u ≠ c v := by
  obtain ⟨x, hx, y, hy, h⟩ := terminal_choice (hl (.inl false)) (hl (.inl true))
    (fun i => L (.inr (i, some true))) (fun _ => hl _)
  choose t ht hi ha using fun i => triangle (fun b => L (.inr (i,b))) (fun _ => hl _) (h i)
  let c : Vertex → C
    | .inl false => x
    | .inl true => y
    | .inr (i,b) => t i b
  refine ⟨c, ?_, ?_⟩
  · rintro ((_ | _) | ⟨i,b⟩)
    · exact hx
    · exact hy
    exact ht i b
  rintro ((_ | _) | ⟨i,b⟩) ((_ | _) | ⟨j,a⟩) hadj
  · contradiction
  · contradiction
  · exact Ne.symm (ha j a hadj).1
  · contradiction
  · contradiction
  · exact Ne.symm (ha j a hadj).2
  · exact (ha i b hadj).1
  · exact (ha i b hadj).2
  obtain ⟨rfl, hn⟩ := hadj
  exact (hi i).ne hn

theorem three : Choosable graph.Adj (fun _ => 3) := by
  intro T L h
  choose S hs hl using fun i => Finset.exists_subset_card_eq (h i)
  obtain ⟨c, hc, hg⟩ := three_exact S hl
  exact ⟨c, fun v => hs v (hc v), hg⟩

/-- Noel, Theorem 1.1, with attainment of the upper bound. -/
theorem counterexample :
    Fintype.card Vertex = 14 ∧
    Choosable graph.Adj (fun _ => 3) ∧
    (∀ k, Choosable graph.Adj (fun _ => k) → 3 ≤ k) ∧
    (∀ v, (two v).card = 2) ∧
    (∀ s c, Legal s c → s.card ≤ 9) ∧
    (∃ s c, Legal s c ∧ s.card = 9) ∧ 3 * 9 < 2 * Fintype.card Vertex :=
  ⟨card_vertex, three, fun _ h => lower (@h), list_size, fun _ _ h => upper h,
    ⟨nine, exampleColor, attained, nine_card⟩, by rw [card_vertex]; decide⟩

end Lec.Noel
