import CondensedFrontier.Quotient

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ} {Y : A}

abbrev mulAdic (p : ℕ) := p • 𝟙 (Adic p)
abbrev residue (p : ℕ) := cokernel (mulAdic p)

lemma adic_mono (hp : 2 ≤ p) : Mono (mulAdic p) := by
  have : Mono (localFromH p) := (local_exact_h p).mono_f
  apply Preadditive.mono_of_cancel_zero
  intro X g h
  rw [mulAdic,Preadditive.comp_nsmul,Category.comp_id] at h
  apply (cancel_mono (localFromH p)).mp
  apply (hom_scale_of_iso _ (local_mul_iso hp)).injective
  dsimp only
  rw [← Preadditive.nsmul_comp,h,zero_comp,smul_zero]

lemma mult_zero (p : ℕ) : p • cokernel.π (mulAdic p) = 0 := by
  have h := cokernel.condition (mulAdic p)
  rwa [mulAdic,Preadditive.nsmul_comp,Category.id_comp] at h

lemma first_factor (p : ℕ) (v : Z ⟶ Y) (hv : p • v = 0) :
    ∃ u : Adic p ⟶ Y, diagonal (fixedBase p) ≫ u = v ∧ p • u = 0 := by
  have h : radix (fixedBase p) ≫ prodπ 0 ≫ v = 0 := by
    rw [radix,Category.assoc,← Category.assoc _ (prodπ 0),tower_proj,
      ← Category.assoc,Preadditive.comp_sub,right_zero,Preadditive.comp_nsmul,right_succ,
      Preadditive.sub_comp,zero_comp,Preadditive.nsmul_comp,← Preadditive.comp_nsmul]
    change 0 - prodπ 0 ≫ (p • v) = 0
    rw [hv,comp_zero,sub_zero]
  let u := cokernel.desc _ _ h
  refine ⟨u,?_,?_⟩
  · rw [diagonal,Category.assoc,cokernel.π_desc,← Category.assoc,start_proj,
      ite_eq_left rfl,Category.id_comp]
  · apply (cancel_epi (cokernel.π (radix (fixedBase p)))).mp
    rw [Preadditive.comp_nsmul,cokernel.π_desc,← Preadditive.comp_nsmul,hv,comp_zero,comp_zero]

lemma first_unique (hp : 2 ≤ p) {u v : Adic p ⟶ Y}
    (hu : p • u = 0) (hv : p • v = 0)
    (he : diagonal (fixedBase p) ≫ u = diagonal (fixedBase p) ≫ v) : u = v := by
  let h := diagonal_sequence (w := fixedBase p) (fun _ => hp)
  have hk : diagonal (fixedBase p) ≫ (u-v) = 0 := by rw [Preadditive.comp_sub,he,sub_self]
  have := h.epi_g
  let d := h.exact.desc (u-v) hk
  have hd : modDiagonal (fixedBase p) ≫ d = u-v := h.exact.g_desc _ _
  have hz : p • d = 0 := by
    apply (cancel_epi (modDiagonal (fixedBase p))).mp
    rw [Preadditive.comp_nsmul,hd,smul_sub,hu,hv,sub_self,comp_zero]
  have hi := local_circle_mul_iso p
  have H : d = 0 := by
    apply (cancel_epi (p • 𝟙 (Circle (fixedBase p)))).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,hz,comp_zero]
  exact sub_eq_zero.mp (hd.symm.trans (by rw [H,comp_zero]))
attribute [local instance] discrete_additive

def multiple (p : ℕ) : ℤ →+ ℤ := p • AddMonoidHom.id _

lemma multiple_exact (p : ℕ) : Function.Exact (multiple p) (Int.castAddHom (ZMod p)) := by
  intro z
  change (z : ZMod p) = 0 ↔ ∃ t : ℤ, p • t = z
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,dvd_def]
  exact exists_congr fun t => by rw [nsmul_eq_mul,eq_comm]

lemma multiple_map (p : ℕ) : discreteArrow (multiple p) = p • 𝟙 (disc ℤ) := by
  unfold discreteArrow
  have he : 𝟙 (disc ℤ) = discreteFunctor.map (𝟙 (ModuleCat.of ℤ ℤ)) := (discreteFunctor.map_id _).symm
  rw [he]
  rw [← discreteFunctor.map_nsmul]
  congr 1

def residueIso (hp : 2 ≤ p) : residue p ≅ disc (ZMod p) := by
  have hinj : Function.Injective (multiple p) := by
    intro a b h
    change p • a = p • b at h
    rw [nsmul_eq_mul,nsmul_eq_mul] at h
    exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) h
  have hs := disc_sequence hinj (multiple_exact p) ZMod.intCast_surjective
  let q := discreteArrow (Int.castAddHom (ZMod p))
  have hq : Epi q := hs.epi_g
  have hpq : p • q = 0 := by
    have hh := disc_zero (multiple_exact p)
    rwa [multiple_map,Preadditive.nsmul_comp,Category.id_comp] at hh
  have hfirst := first_factor p (unitDiscrete.hom ≫ q)
    (by rw [← Preadditive.comp_nsmul,hpq,comp_zero])
  let u := hfirst.choose
  have hu : diagonal (fixedBase p) ≫ u = _ := hfirst.choose_spec.1
  have hz : p • u = 0 := hfirst.choose_spec.2
  let a := cokernel.desc (mulAdic p) u
    (by rw [mulAdic,Preadditive.nsmul_comp,Category.id_comp,hz])
  let v := unitDiscrete.inv ≫ diagonal (fixedBase p) ≫ cokernel.π (mulAdic p)
  have hv : discreteArrow (multiple p) ≫ v = 0 := by
    rw [multiple_map,Preadditive.nsmul_comp,Category.id_comp]
    unfold v
    rw [← Preadditive.comp_nsmul,← Preadditive.comp_nsmul,mult_zero,comp_zero,comp_zero]
  let b := hs.exact.desc v hv
  have hb : q ≫ b = v := hs.exact.g_desc _ _
  have ha : cokernel.π (mulAdic p) ≫ a = u := cokernel.π_desc _ _ _
  refine ⟨a,b,?_,?_⟩
  · apply (cancel_epi (cokernel.π (mulAdic p))).mp
    rw [← Category.assoc,ha,Category.comp_id]
    apply first_unique hp _ (mult_zero p)
    · rw [← Category.assoc,hu,Category.assoc,hb]
      exact unitDiscrete.hom_inv_id_assoc _
    rw [← Preadditive.nsmul_comp,hz,zero_comp]
  · apply (cancel_epi q).mp
    rw [← Category.assoc,hb,Category.comp_id]
    unfold v
    rw [Category.assoc,Category.assoc,ha,hu,Iso.inv_hom_id_assoc]

end CondensedFrontier
