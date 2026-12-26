import AlgebraicLifting.GTheorem.GenericLefschetz
import AlgebraicLifting.PolytopeEuler.Simple
import AlgebraicLifting.PolytopeEuler.Second

/-! Passing from exposed faces to the generic reduction over the binary rational function field. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
open Module PolytopeEuler PolytopeEuler.Star HStar LogConcave.Fan

variable {d : ℕ} {s : Finset (Fin d → ℝ)} {o : Fin d → ℝ}
variable {B : TopFan s o} {q : U d}

def facets (B : TopFan s o) (t : B.roof) := outer B t
def opens (B : TopFan s o) (q : U d) (t : B.roof) := B.negative q t

theorem roof_shell (c : Context s o) (g : Direction B q) :
    Shell (facets B) (opens B q) (fun t => q t.val) := by
  refine ⟨fun t => g.subset t.property,?_,?_,?_⟩
  · rintro S ⟨x,hx⟩
    have h : S ∈ patches B := mem_patches.mpr ⟨x,x.property,hx⟩
    rw [g.cover] at h
    obtain ⟨y,hy,h'⟩ := mem_biUnion.mp h
    exact ⟨⟨y,hy⟩,(mem_interval (g.subset hy)).mp h'⟩
  · intro t u h hne
    exact Cap.lower_vertex g.trans t.property ((B.mem_roof _).mp u.property).1.1
      (fun _ hi => (mem_outer.mp (h hi)).2.2) (fun e => hne (Subtype.ext e))
  intro t u h hne
  exact upper_vertex g t.property u.property (fun _ hi =>
    (mem_outer.mp (h ((@Finset.mem_sdiff (Row s) (fun a b => Classical.propDecidable (a=b)) _ _ _).mpr (mem_sdiff.mp hi)))).2.2)
    (c.roof_center u.property) (fun e => hne (Subtype.ext e))

theorem step_count (c : Context s o) (g : Direction B q) (k : ℕ) :
    h s k = (Fintype.card (Step (opens B q) k) : ℤ) := by
  rw [shell_coeff c g,← Fintype.card_coe]
  let e : ↥(B.layer q k) ≃ Step (opens B q) k := {
    toFun := fun x => ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(mem_filter.mp x.property).2⟩
    invFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,x.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]

theorem top_roof {ι K : Type} [Fintype ι] [Field K] {μ : ι → Poly (Row s) K}
    (c : Context s o) (hs : Parameters (facets B) μ) : Top (facets B) μ := by
  intro t
  obtain ⟨r,hr,e⟩ := last_direction c t.property
  have h := tile_ne (roof_shell c hr) hs t
  rw [opens,e] at h
  exact h

abbrev coeffs (s : Finset (Fin d → ℝ)) := (generic : Option (Fin d) → Row s → Func (Fin d) (Row s))

theorem size_roof (c : Context s o) (t : B.roof) :
    (facets B t).card = Fintype.card (Fin d) := by
  rw [facets,c.outer_card t.property,Fintype.card_fin]

theorem valid (c : Context s o) (B : TopFan s o) :
    Parameters (facets B) (params (coeffs s)) := generic_parameters (size_roof c)

end AlgebraicLifting.GTheorem
