import GraphMatroidFrontierCore.RowSearch
namespace GraphMatroidFrontier
open Function
variable {X : Type} {G : Type*} [DecidableEq X] [Group G]
theorem pointedCount [Finite X] (m : X → X → X) (e : X ≃ G)
    (hm : ∀ x y, e (m x y) = e x * e y) (x y : X) (xs : List X)
    (nd : (x::xs).Nodup) (all : ∀ i, i ∈ x::xs) :
    Total G = Nat.card X * search m (x::xs) xs [y] [m x y] := by
  let T := Subtype (Clear m (x::xs) [] [])
  have z : Total G = Nat.card T := by
    unfold T
    rw [searchCount m _ nd all _ _ _ nd,← searchAll m _ nd all]
    symm
    apply Nat.card_congr
    refine (Equiv.arrowCongr e e).subtypeEquiv fun f => ?_
    have he : (fun a => a*e (f (e.symm a))) = e ∘ (fun i => m i (f i)) ∘ e.symm := by
      funext a; simp [hm]
    have hi (q : X → X) : Injective q ↔ Injective (e ∘ q ∘ e.symm) := by
      refine ⟨fun h => e.injective.comp (h.comp e.symm.injective),fun h i j hh => ?_⟩
      apply e.injective
      apply h
      simp [hh]
    change _ ↔ Injective (fun i => e (f (e.symm i))) ∧ Injective (fun i => i*e (f (e.symm i)))
    rw [he]
    exact and_congr (hi f) (hi _)
  let r := fun (a : G) (f : T) => fun i => e.symm (e (f.val i) * a)
  have hr (a : G) (f : T) : Clear m (x::xs) [] [] (r a f) := by
    refine ⟨fun i hi => (hi (all i)).elim, fun _ _ => by simp,fun i hi j hj h => ?_⟩
    apply f.property.2.2 i hi j hj
    rcases h with h|h
    · left; simpa [r] using h
    · right
      apply e.injective
      have h' := congrArg e h
      simpa [hm,r,← mul_assoc] using h'
  let a := fun g : G => (⟨fun f => ⟨r g f,hr g f⟩,fun f => ⟨r g⁻¹ f,hr g⁻¹ f⟩,
    fun f => Subtype.ext (funext fun i => by simp [r]),
    fun f => Subtype.ext (funext fun i => by simp [r])⟩ : T ≃ T)
  rw [z,← searchCount m _ nd all _ _ _ (List.nodup_cons.mp nd).2,
    ← splitClear m x y xs [] [] (List.nodup_cons.mp nd).1 (by simp)]
  refine cardFibers (fun f : T => f.val x) _ (fun i => ?_)
  apply sameSize (a ((e i)⁻¹*e y))
  intro f
  change f.val x = i ↔ e.symm (e (f.val x) * ((e i)⁻¹ * e y)) = y
  rw [Equiv.symm_apply_eq,← mul_assoc,mul_eq_right, mul_inv_eq_one,e.injective.eq_iff]

end GraphMatroidFrontier
