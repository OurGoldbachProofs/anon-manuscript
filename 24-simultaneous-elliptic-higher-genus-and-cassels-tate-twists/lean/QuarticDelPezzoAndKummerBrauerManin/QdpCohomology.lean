module
public import QuarticDelPezzoAndKummerBrauerManin.QdpRepresentatives

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] [Fintype G] (A : Action G)

theorem encode_surjective (t : Slot) : Function.Surjective (encode A t) := by
  intro c
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective (boundaries A) c
  change classOf A x = c at hx
  let y := x - diagCycle A (potential A x.val t)
  let v := potential A y.val
  have hy : Cocycle A y.val := y.property
  have hi : Integrates A y.val v := hy.integrate
  have hc : classOf A y = c := by simp only [y,map_sub,diag_zero,sub_zero,hx]
  have ht : v t % 2 = 0 := by
    by_cases he : A.Active t
    · obtain ⟨g,hp,hs⟩ := he
      have a := integrates_sub A (show Cocycle A x.val from x.property).integrate
        (diag_lift A (potential A x.val t))
      have e := (hi.loop_value hp hs).trans (a.loop_value hp hs).symm
      rw [e, Pi.sub_apply, sub_self]; rfl
    · exact potential_inactive A y.val t he
  have ha : Admissible A t (parity v) := by
    refine ⟨(parity_zero _).mpr ht, fun i h => (parity_zero _).mpr
      (potential_inactive A y.val i h), hi.stable, ?_⟩
    intro g
    rw [row_on_parity, hi.sum, parity_zero]
    exact hy.root g
  let a : code A t := ⟨parity v,ha⟩
  exact ⟨a, (equal_class A (rep_lift A t a) hi (read_digits a.val)).trans hc⟩

/-- The normalized norm kernel computes first cohomology for every finite signed action. -/
noncomputable def hOneEquiv (t : Slot) (ht : Pivot A t) : code A t ≃+ HOne A :=
  AddEquiv.ofBijective (encode A t) ⟨encode_injective A t ht, encode_surjective A t⟩

theorem double_class (c : HOne A) : c + c = 0 := by
  obtain ⟨x,rfl⟩ := encode_surjective A 0 c
  have h : x+x = 0 := by
    apply Subtype.ext
    funext i
    exact CharTwo.add_self_eq_zero (x.val i)
  rw [← map_add, h, map_zero]

end Qdp
