module
public import QuarticDelPezzoAndKummerBrauerManin.QdpWeyl
public import QuarticDelPezzoAndKummerBrauerManin.QdpLines
public import QuarticDelPezzoAndKummerBrauerManin.QdpIsometry
public import QuarticDelPezzoAndKummerBrauerManin.QdpRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

def carry (g : Weyl) (x : Mark) : Mark :=
  ⟨fun j => g.b (g.p.symm j) + x.val (g.p.symm j), by
    rw [Finset.sum_add_distrib,Equiv.sum_comp,Equiv.sum_comp,g.even,x.property,zero_add]⟩

theorem carry_apply (g : Weyl) (x : Mark) (i : Slot) :
    (carry g x).val (g.p i) = g.b i + x.val i := by simp [carry]

theorem carry_mul (g h : Weyl) (x : Mark) : carry (g*h) x = carry g (carry h x) := by
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl⟩ := ((g*h).p).surjective j
  rw [carry_apply]
  change (g.b (h.p i) + h.b i) + x.val i = (carry g (carry h x)).val (g.p (h.p i))
  rw [carry_apply,carry_apply,add_assoc]

theorem carry_sends (g : Weyl) (x : Mark) : Sends weylAction g (line x) (line (carry g x)) := by
  refine ⟨by rw [line_degree,line_degree],fun i => ?_⟩
  change weight _ (g.p i) = signBit (g.b i) * weight _ i
  rw [line_weight,line_weight,carry_apply]
  exact (show ∀ u v : Bit, 2*((u+v).val:ℤ)-1 = signBit u * (2*(v.val:ℤ)-1) by decide) _ _

theorem carry_isometry (g : Weyl) (x y : Mark) :
    pair (line (carry g x)) (line (carry g y)) = pair (line x) (line y) :=
  sends_pair weylAction (carry_sends g x) (carry_sends g y)

theorem all_subgroups (H : Subgroup Weyl) :
    ∃ d : ℕ, d ≤ 2 ∧ Nonempty (HOne (onSubgroup H) ≃+ (Fin d → Bit)) :=
  by
    let _ : Fintype H := Fintype.ofFinite H
    exact hOne_classification (onSubgroup H)

end Qdp
