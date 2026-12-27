module

public import StructuralGraphsAndMatroidFlow.ColrFan

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open Relation SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {d a b : ℕ} {x y z : V} {c : V → V → ℕ}

/-- In the absence of an extension, any missing color at a fan tip forces an
alternating chain all the way to the center. -/
lemma fan_kempe [Fintype V] (h : Clipped G H x y) (hc : EdgeColors H d c)
    (bad : ¬∃ g, EdgeColors G d g) (ha : a < d) (hx : Absent H c x a)
    (hz : Fan H c x y z) (hb : b < d) (hz' : Absent H c z b) :
    Kempe H c x a b z := by
  let g := kempeSwitch H c x a b
  have hg : EdgeColors H d g := kempeSwitch_valid hc hx ha hb
  have center : g x = c x := kempeSwitch_center H c x a b
  have hb' : ∀ u, Fan H g x y u → ¬Absent H g u a := by
    intro u hu hu'
    obtain ⟨w, hw, he⟩ := fan_forces_spoke h hg bad hu ha hu'
    rw [center] at he
    exact hx w hw he
  have force : ∀ u, Fan H g x y u → Absent H c u b → Kempe H c x a b u := by
    intro u hu hm
    by_contra h'
    apply hb' u hu
    intro w hw he
    simp only [g, kempeSwitch, ite_eq_right h'] at he
    exact hm w hw ((Equiv.swap_apply_eq_iff.mp he).trans (Equiv.swap_apply_left a b))
  apply force z _ hz'
  clear hz'
  induction hz with
  | refl => exact ReflTransGen.refl
  | @tail u v _ step ih =>
    apply ReflTransGen.tail ih
    refine ⟨step.1, ?_⟩
    rw [center]
    by_cases hk : Kempe H c x a b u
    · simpa only [Absent, g, kempeSwitch, ite_eq_left hk] using step.2
    have hne : c x v ≠ a := hx v step.1
    have hne' : c x v ≠ b := by
      intro he
      exact hk (force u ih (he ▸ step.2))
    intro w hw he
    simp only [g, kempeSwitch, ite_eq_right hk] at he
    exact step.2 w hw ((Equiv.swap_apply_eq_iff.mp he).trans
      (Equiv.swap_apply_of_ne_of_ne hne hne'))

/-- Counting distinct missing colors in the fan precludes an obstruction. -/
theorem vizing_extend [Fintype V] [DecidableRel H.Adj] (h : Clipped G H x y)
    (hc : EdgeColors H d c) (hd : ∀ v, H.degree v < d) :
    ∃ g, EdgeColors G d g := by
  by_contra bad
  choose b hb hm using fun v => exists_absent c (hd v)
  have step : ∀ v, Fan H c x y v → ∃ w, H.Adj x w ∧ c x w = b v := fun v hv =>
    fan_forces_spoke h hc bad hv (hb v) (hm v)
  choose! f hf he using step
  let S := univ.filter (Fan H c x y)
  have hy : y ∈ S := mem_filter.mpr ⟨mem_univ _, ReflTransGen.refl⟩
  have hf' : Set.MapsTo f S (S.erase y) := by
    intro v hv
    have hr := (mem_filter.mp hv).2
    refine mem_erase.mpr ⟨(h.spoke.mp (hf v hr)).2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact ReflTransGen.tail hr ⟨hf v hr, by rw [he v hr]; exact hm v⟩
  have hi : Set.InjOn f S := by
    intro u hu v hv huv
    have hfu := (mem_filter.mp hu).2
    have hfv := (mem_filter.mp hv).2
    have eq : b u = b v := by rw [← he u hfu, ← he v hfv, huv]
    have hm' : Absent H c v (b u) := eq.symm ▸ hm v
    exact kempe_end_unique hc
      (fan_kempe h hc bad (hb x) (hm x) hfu (hb u) (hm u)) (hm u)
      (fan_kempe h hc bad (hb x) (hm x) hfv (hb u) hm') hm'
  exact (card_lt_card (erase_ssubset hy)).not_ge (card_le_card_of_injOn f hf' hi)

/-- Vizing's theorem in strict degree bound form. -/
theorem vizing_bound [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).ncard < d) : ∃ c, EdgeColors G d c := by
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    by_cases h : G = ⊥
    · subst G
      exact ⟨fun _ _ => 0, by simp [EdgeColors]⟩
    obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.mp h
    let H := G.deleteEdges {s(x, y)}
    have hclip : Clipped G H x y := by
      refine ⟨hxy, ?_⟩
      intro u v
      simp only [H, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    have hlt : H < G := lt_of_le_not_ge hclip.sub fun hh =>
      (hclip.spoke.mp (hh hxy)).2 rfl
    have hd' : ∀ v, (H.neighborSet v).ncard < d :=
      fun v => (Set.ncard_le_ncard (show H.neighborSet v ⊆ G.neighborSet v from fun _ h => hclip.sub h)).trans_lt (hd v)
    obtain ⟨c, hc⟩ := ih H hlt hd'
    exact vizing_extend hclip hc (by simpa only [ncard_neighborSet] using hd')

theorem vizing [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c, EdgeColors G (G.maxDegree + 1) c :=
  vizing_bound G _ (fun v => by rw [ncard_neighborSet]; exact Nat.lt_succ_of_le (G.degree_le_maxDegree v))

end StructuralGraphsAndMatroidFlow
