import TwistCompatibility.Genus2.Local.OrbitCounting
import TwistCompatibility.Genus2.Family.PencilEvaluation

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

open TwistCompatibility.Genus2.Curves.Extension (rank_exact)
open TwistCompatibility.Genus2.Curves.Pencil (join)

/-- Fixed width of the coefficient words, with an explicit row of JN and
JΔ for each coordinate. -/
def entries (d : Words) : List ℕ := [d.1,d.2.1,d.2.2.1,d.2.2.2]

def high (d : Words) := (entries d).map weil
def low (d : Words) := (nil (entries d)).map weil

abbrev Fits (d : Words) (M : Mat) : Prop :=
  bounded 4 (low d) = true ∧ bounded 4 (high d) = true ∧
  (show Mat from matrix 4 (low d)) = M ∧ (show Mat from matrix 4 (high d)) = M + J

variable {d : Words} {M : Mat} {x : ℕ}

theorem width_one (h : Fits d M) (hx : x < 1024) :
    ∀ u ∈ atOne (entries d) (background x), u < 2^4 :=
  zip_bound (rows_lt hx) (bounded_spec.mp h.2.1) _ fun _ _ ha hb => Nat.xor_lt_two_pow ha hb

theorem width_omega (h : Fits d M) (hx : x < 1024) :
    ∀ u ∈ atOmega (entries d) (background x), u < 2^(2*4) := by
  have hu : ∀ u ∈ atOne (nil (entries d)) (background x), u < 2^4 :=
    zip_bound (rows_lt hx) (bounded_spec.mp h.1) _ fun _ _ ha hb => Nat.xor_lt_two_pow ha hb
  apply zip_bound hu (bounded_spec.mp h.2.1)
  intro a b ha hb
  rw [Nat.shiftLeft_eq]
  omega

theorem row_one (h : Fits d M) (x : ℕ) :
    matrix 4 (atOne (entries d) (background x)) = form x + (M+J) := by
  rw [← h.2.2.2]
  ext i j
  simp only [matrix,form,atOne,high,List.get_eq_getElem,List.getElem_zipWith,bits_xor]
  rfl

theorem row_omega {ω : 𝕂} (hw : ω^2 = 1 + ω) (h : Fits d M) (hx : x < 1024) :
    extensionMatrix ω 4 (atOmega (entries d) (background x)) = deform ω M (form x) := by
  have hu : ∀ u ∈ atOne (nil (entries d)) (background x), u < 2^4 :=
    zip_bound (rows_lt hx) (bounded_spec.mp h.1) _ fun _ _ ha hb => Nat.xor_lt_two_pow ha hb
  rw [omega_value hw,←h.2.2.2,←h.2.2.1]
  ext i j
  let y := atOne (nil (entries d)) (background x)
  have hb := hu (y.get i) (List.get_mem y i)
  obtain ⟨h₁,h₂⟩ := join 4 ((high d).get i) (y.get i) hb j
  change toField ω (bits 8 ((atOmega (entries d) (background x)).get i)) j = _
  have he : (atOmega (entries d) (background x)).get i =
      y.get i + ((high d).get i <<< 4) := by
    change Fin 4 at i
    fin_cases i <;> rfl
  rw [he]
  let f := ZMod.castHom (dvd_refl 2) 𝕂
  change _ = f (bits 4 ((background x).get i) j + bits 4 ((low d).get i) j) +
    ω * f (bits 4 ((high d).get i) j)
  simp only [toField,h₁,h₂]
  have hy : y.get i = (background x).get i ^^^ (low d).get i := by
    change Fin 4 at i
    fin_cases i <;> rfl
  rw [hy,bits_xor,Pi.add_apply]

theorem singular_spec (h : Fits d M) (hx : x < 1024) :
    singularEnds M (form x) = singular (entries d) (background x) := by
  unfold singularEnds singular
  rw [rank_form hx,Curves.rank_eq _ _ (width_one h hx),row_one h]
  rfl

theorem escape_spec {ω : 𝕂} (hw : ω^2 = 1 + ω) (h : Fits d M) (hx : x < 1024) :
    escape ω M (form x) =
    (rankFour 4 (atOmega (entries d) (background x)) == 8) := by
  apply Bool.eq_iff_iff.mpr
  rw [escape,beq_iff_eq,beq_iff_eq,rank_exact hw (width_omega h hx),row_omega hw h hx]
  change (deform ω M (form x)).rank = 4 ↔ 2 * (deform ω M (form x)).rank = 8
  omega

/-- The original word computation agrees with the matrix count, including
coefficient choices outside the four previously evaluated operators. -/
theorem tally_exact {ω : 𝕂} (hw : ω^2 = 1 + ω) (h : Fits d M) :
    tally ω M = counts (entries d) := by
  simp only [tally,counts,allBackgrounds,space,←List.countP_eq_length_filter,List.countP_filter,
    List.countP_map]
  apply congrArg₂ Prod.mk
  · apply List.countP_congr
    intro x hx
    rw [Function.comp_apply,Function.comp_apply,singular_spec h (List.mem_range.mp hx)]
  · apply List.countP_congr
    intro x hx
    rw [Function.comp_apply,Function.comp_apply,singular_spec h (List.mem_range.mp hx),
      escape_spec hw h (List.mem_range.mp hx)]


end TwistCompatibility.Genus2.Local.Orbit
