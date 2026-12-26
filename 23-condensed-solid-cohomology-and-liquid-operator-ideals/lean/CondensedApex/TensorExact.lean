import CondensedApex.GridMono
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Grid
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Tensor CondensedFrontier.Scale
attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ}

variable {X : A}

def rowSeq (p : ℕ) (X : A) : ShortComplex A :=
  ShortComplex.mk (actPair (𝟙 X) (inc p)) (actPair (𝟙 X) (proj p)) (by
    have e : inc p ≫ proj p = 0 := cokernel.condition _
    rw [act_right,act_right,← Functor.map_comp,e]
    exact (Solid.coeff (D₀ X) 0).map_zero _ _)

lemma clean_exchange {Y : A} (h : Clean (D₀ X) Y) : Clean (D₀ Y) X :=
  fun j hj => (h j hj).of_iso ((embedSolid ⋙ homologyFunctor A j).mapIso (β_ _ _))

theorem clean_third (hp : Nat.Prime p)
    (hc : Clean (D₀ X) (integral p)) (hb : Clean (D₀ X) (series p))
    (hm : Mono (actPair (𝟙 X) (inc p))) : Clean (D₀ X) (corona p) := by
  intro j hj
  apply Tensor.Resolution.shift (D₀ X) (short_quotient (integral_mono hp.two_le)) j (hb j hj)
  change Mono ((Solid.coeff (D₀ X) (j+1)).map (inc p))
  by_cases hz : j+1 = 0
  · rw [hz]
    rw [act_right] at hm
    exact hm
  exact (hc _ hz).mono _

theorem row_exact (hp : Nat.Prime p)
    (hc : Clean (D₀ X) (integral p)) (hm : Mono (actPair (𝟙 X) (inc p))) :
    (rowSeq p X).ShortExact := by
  let := (solidLeft (D₀ X)).shift
  have := (solidLeft (D₀ X)).triangulated
  have hs := short_quotient (integral_mono hp.two_le)
  have ht := (Solid.action (D₀ X)).map_distinguished _ hs.singleTriangle_distinguished
  unfold rowSeq
  simp only [act_right] at hm ⊢
  exact { exact := HomologySequence.exact₂ _ ht 0
          mono_f := hm
          epi_g := (HomologySequence.exact₃ _ ht 0 1 rfl).epi_f ((hc 1 one_ne_zero).eq_of_tgt _ _) }

theorem bc_clean (hp : Nat.Prime p) : Clean (D₀ (series p)) (integral p) := by
  have := series_flat hp
  exact pass_union hp _ (stage_off hp.two_le)

theorem bq_clean (hp : Nat.Prime p) : Clean (D₀ (series p)) (corona p) :=
  clean_third hp (bc_clean hp) (stage_off hp.two_le) (col_mono hp)

def at_zero {Y : A} (h : Clean (D₀ X) Y) :
    D₀ X ⊗ D₀ Y ≅ D₀ (pairAt X Y) :=
  atHeart _ ((isDerivedLightSolid_iff_homology _).mp (D₀ X ⊗ D₀ Y).property 0)
    h (Iso.refl _)

def quotientModel (hp : Nat.Prime p) (hc : Clean (D₀ X) (integral p))
    (hm : Mono (actPair (𝟙 X) (inc p))) :
    pairAt X (corona p) ≅ cokernel (actPair (𝟙 X) (inc p)) :=
  have hs := row_exact hp hc hm
  have := hs.epi_g
  hs.exact.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit (parallelPair (actPair (𝟙 X) (inc p)) 0))

end CondensedApex.Grid
