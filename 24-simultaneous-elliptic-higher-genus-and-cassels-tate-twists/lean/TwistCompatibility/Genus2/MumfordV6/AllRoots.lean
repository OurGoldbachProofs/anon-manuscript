import TwistCompatibility.Genus2.MumfordV6.ShapeLarge
import TwistCompatibility.Genus2.MumfordV6.CenterCubic
import TwistCompatibility.Genus2.MumfordV6.CenterTwo
import TwistCompatibility.Genus2.MumfordV6.CubicTriple
import TwistCompatibility.Genus2.MumfordV6.Finite
import TwistCompatibility.Genus2.MumfordV6.Unique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
open scoped Classical
local notation "F" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d : ℚ_[p]}

/-- Every split quintic has four independent local point classes.
No condition on the reduction type, depth parities or leading class. -/
theorem point_rank (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    finrank F (image r d) = 4 := by
  refine le_antisymm ((Submodule.finrank_mono (image_le hr hd)).trans
    (rank_at_most_four hp hr hd)) (Tree.by_cases_tree hp ?_ hr hd)
  rintro s a hs ha (h|h|h)
  · exact Tree.one hp hs ha h
  · exact Tree.two hp hs ha h
  exact Tree.triple hp hs ha h

theorem divisor_eq_pointSpan (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    divisorSpan r d = image r d := by
  exact (Submodule.eq_of_le_of_finrank_le (image_le hr hd)
    ((rank_at_most_four hp hr hd).trans_eq (point_rank hp hr hd).symm)).symm

theorem projection_rank (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    finrank F (space r d) = 4 := by
  have h : Function.Injective (project.domRestrict (image r d)) := fun x y hxy =>
    Subtype.ext (project_injective (sum_image x.property) (sum_image y.property) hxy)
  rw [space,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj h,point_rank hp hr hd]

theorem lagrangian (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    image r d = (form (bit (-1 : ZMod p))).orthogonal (image r d ⊔ constants) := by
  have he := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := form (bit (-1 : ZMod p))) (image r d ⊔ constants)
  have hg := Submodule.finrank_sup_add_finrank_inf_eq (image r d) constants
  rw [disjoint_constants,constants_rank,finrank_bot,add_zero] at hg
  have hf : finrank F Five = 10 := by simp [Five,Module.finrank_pi_fintype,Module.finrank_prod]
  rw [perfect,inf_bot_eq,finrank_bot,hf,hg,point_rank hp hr hd] at he
  apply Submodule.eq_of_le_of_finrank_le ((image_le hr hd).trans (annihilator hp hr hd))
  rw [point_rank hp hr hd]
  exact (show ∀ n : ℕ, 4+2+n = 10+0 → n ≤ 4 by omega) _ he

theorem all_reduced (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (z : Five) :
    represented r d z ↔ z ∈ image r d := by
  rw [represented_iff hr hd,divisor_eq_pointSpan hp hr hd]

def divisorImage (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) : Set Five :=
  Set.range fun P : Pair (polynomial r d) => descent r d P.u

theorem exact_image (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    divisorImage r d = (image r d : Set Five) := by
  ext z
  rw [SetLike.mem_coe,← all_reduced hp hr hd]
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P.u,P.v,⟨P.monic,P.small,P.reduced,P.on_curve⟩,rfl⟩
  rintro ⟨u,v,⟨hm,hn,hl,hv⟩,rfl⟩
  exact ⟨⟨u,v,hm,hn,hl,hv⟩,rfl⟩

theorem size_sixteen (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    (divisorImage r d).ncard = 16 := by
  rw [exact_image hp hr hd,← Nat.card_coe_set_eq]
  change Nat.card (image r d) = 16
  rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,point_rank hp hr hd]

  decide

attribute [local irreducible] Sampling.compressedRows Quadratic.extra

theorem no_escape (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    Quadratic.missing r d = ∅ := by
  rw [Quadratic.missing,Set.sdiff_eq_empty]
  intro z hz
  exact (all_reduced hp hr hd z).mp ((Quadratic.represented_iff_samples hp hr hd).mpr (.inr hz))

/-- A single point sampler for all twists suffices for the entire
degree-two descent image, including the irreducible abscissas. -/
theorem point_algorithm (hp : p ≠ 2) (hr : Function.Injective r) :
    ∃ w, (Sampling.compressed r w).card ≤ 5+20*(p-1+4) ∧
      ∀ d, d ≠ 0 → divisorImage r d =
        (Submodule.span F (Sampling.compressedRows r d w : Set Five) : Set Five) := by
  obtain ⟨w,hw,hs⟩ := Sampling.bounded_search hp hr
  exact ⟨w,hw,fun _ hd => by rw [exact_image hp hr hd,hs]⟩

end TwistCompatibility.Genus2.MumfordV6
