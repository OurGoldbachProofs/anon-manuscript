import AlgebraicLifting.LogConcave.PolarFacet
import AlgebraicLifting.Ehrhart.BMEquality

/-! A null direction on all mixed faces preserves face volume along
a short segment. The equality case of Brunn–Minkowski turns this
into translation and recovers the support numbers at adjacent rows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.ChamberPolar

open MeasureTheory Function Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

variable {m : ℕ} {D : Chamber m ρ} {f : (ρ → ℝ) → Shape (n+1)}


open AlgebraicLifting.Ehrhart.Brunn

theorem facet_volume_eq (a : LinearBodies D.C f) {r k : ρ → ℝ}
    (hr : r ∈ D.C) (hk : k ∈ D.C)
    (h : ∀ U : Fin n → ρ → ℝ, (∀ j, U j ∈ D.C) →
      mixedVolume (Fin.cons (f k) (fun j => f (U j))) =
      mixedVolume (Fin.cons (f r) (fun j => f (U j)))) :
    volume.real (f k) = volume.real (f r) := by
  let V := fun g : Fin (n+1) → ρ → ℝ => mixedVolume (fun j => f (g j))
  have hu (g : Fin (n+1) → ρ → ℝ) (hg : ∀ j, g j ∈ D.C) (j : Fin (n+1)) :
      V (update g j k) = V (update g j r) := by
    let σ := Equiv.swap 0 j
    let U := fun l : Fin n => g (σ l.succ)
    have e (x : ρ → ℝ) : V (update g j x) =
        mixedVolume (Fin.cons (f x) (fun l => f (U l))) := by
      unfold V
      rw [← cons_map,← mixed_perm _ σ]
      apply congrArg (mixedVolume (ι := Fin (n+1)))
      funext l
      have hz : σ 0 = j := Equiv.swap_apply_left _ _
      cases l using Fin.cases with
      | zero => simp only [hz,update_self,Fin.cons_zero]
      | succ l =>
        have hne : σ l.succ ≠ j := fun hl => Fin.succ_ne_zero l (σ.injective (hl.trans hz.symm))
        rw [update_of_ne hne,Fin.cons_succ]
    rw [e,e]
    exact h U fun _ => hg _
  have hall (s : Finset (Fin (n+1))) : V (fun j => if j ∈ s then k else r) = V (fun _ => r) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      let g := fun i => if i ∈ s then k else r
      have hg (i) : g i ∈ D.C := by unfold g; split <;> assumption
      have he : (fun i => if i ∈ insert j s then k else r) = update g j k := by
        funext i
        by_cases hi : i = j <;> simp [hi,g]
      have he' : update g j r = g := by
        simpa only [show g j = r from ite_eq_right hj] using update_eq_self j g
      rw [he,hu g hg,he']
      exact ih
  have he := hall univ
  simp only [mem_univ,↓reduceIte,V,mixedVolume_unmixed _ (a.body _ hk).convex (a.body _ hk).ne,
    mixedVolume_unmixed _ (a.body _ hr).convex (a.body _ hr).ne] at he
  exact mul_left_cancel₀ (by positivity) he

theorem facet_translation (a : LinearBodies D.C f) {r k : ρ → ℝ}
    (hr : r ∈ D.C) (hk : k ∈ D.C) (hv : volume.real (f k) = volume.real (f r))
    (hm : volume.real (f ((2:ℝ)⁻¹ • (r+k))) = volume.real (f r)) :
    ∃ z, f k = {z} + f r := by
  have he : radius (f k) = radius (f r) := by rw [radius,radius,hv]
  have h : radius (f ((2:ℝ)⁻¹ • (r+k))) = radius (f r) := by rw [radius,radius,hm]
  rw [a.scale _ _ (D.add hr hk) (by norm_num),a.add _ _ hr hk,radius_smul (by norm_num)] at h
  have p := a.body _ hr
  have q := a.body _ hk
  obtain ⟨z,hz⟩ := equality_homothety p.compact q.compact p.convex q.convex
    (a.pos _ hr) (a.pos _ hk) (by rw [he]; linarith)
  rw [he,div_self (radius_pos (a.pos _ hr)).ne',one_smul] at hz
  exact ⟨z,hz.trans Set.singleton_add.symm⟩

variable [DecidableEq ρ] [Fintype ρ]

omit [Fintype ρ] in
theorem facet_preserve {D : Chamber (n+1) ρ} (p : ChamberPolar D) (i : ρ)
    {r w : ρ → ℝ} (hr : r ∈ D.C)
    (hw : ∀ U : Fin n → ρ → ℝ, (∀ j, U j ∈ D.C) →
      p.T (Fin.cons (Pi.single i 1) (Fin.cons w U)) = 0)
    (a : LinearBodies D.C f) {c : ℝ} (hc : 0 < c)
    (he : ∀ g : Fin (n+1) → ρ → ℝ, (∀ j, g j ∈ D.C) →
      p.T (Fin.cons (Pi.single i 1) g) = c * mixedVolume (fun j => f (g j)))
    (s : ℝ) (hk : r - s • w ∈ D.C) : volume.real (f (r - s • w)) = volume.real (f r) := by
  apply facet_volume_eq a hr hk
  intro U hU
  apply mul_left_cancel₀ hc.ne'
  rw [← cons_map,← cons_map,← he _ (cons_in hk hU),← he _ (cons_in hr hU)]
  let g : Fin (n+2) → ρ → ℝ := Fin.cons (Pi.single i 1) (Fin.cons r U)
  have e := p.T.map_update_sub g (Fin.succ 0) r (s • w)
  rw [p.T.map_update_smul] at e
  simp only [g,← Fin.cons_update,Fin.update_cons_zero,hw _ hU,smul_zero,sub_zero] at e
  exact e

omit [DecidableEq ρ] [Fintype ρ] in
theorem facet_matching {i : ρ} {e : FacetCoordinates m} (he : ∀ t y, D.L i (e (t,y)) = t)
    {r k : ρ → ℝ} (hr : r ∈ D.C) (hk : k ∈ D.C) {z : Fin m → ℝ}
    (hz : face D e i k = {z} + face D e i r)
    (j : ρ) (hj : ∃ x ∈ D.K r, D.L i x = r i ∧ D.L j x = r j) :
    D.L j (e (k i - r i,z)) = k j - r j := by
  obtain ⟨x,hx,hxi,hxj⟩ := hj
  obtain ⟨y,hy,_,ha⟩ := Fan.strong_isomorphism hr hk hx
  have hyi : D.L i y = k i := show i ∈ Fan.active D.L k y by rw [← ha]; exact hxi
  have hyj : D.L j y = k j := show j ∈ Fan.active D.L k y by rw [← ha]; exact hxj
  have hshift (u : Fin m → ℝ) :
      e (k i - r i,z) + e (r i,u) = e (k i,z+u) := by rw [← map_add,Prod.mk_add_mk,sub_add_cancel]
  apply le_antisymm
  · have hmem : (e.symm x).2 ∈ face D e i r := by
      change e (r i,_) ∈ D.K r
      rwa [Facet.coordinates_of he hxi]
    have h' : z + (e.symm x).2 ∈ face D e i k := by
      rw [hz]
      exact Set.add_mem_add (Set.mem_singleton z) hmem
    have h := h' j
    rw [← hshift,Facet.coordinates_of he hxi,map_add,hxj] at h
    exact le_sub_iff_add_le.mpr h
  have hmem : (e.symm y).2 ∈ face D e i k := by
    change e (k i,_) ∈ D.K k
    rwa [Facet.coordinates_of he hyi]
  rw [hz] at hmem
  obtain ⟨_,rfl,u,hu,hzu⟩ := Set.mem_add.mp hmem
  have h := hshift u
  rw [hzu,Facet.coordinates_of he hyi] at h
  rw [← h,map_add] at hyj
  linarith only [hyj,hu j]

theorem facet_rigid {D : Chamber (n+2) ρ} (p : ChamberPolar D) (i : ρ)
    {r w : ρ → ℝ} (hr : r ∈ D.C)
    (hw : ∀ U : Fin (n+1) → ρ → ℝ, (∀ j, U j ∈ D.C) →
      p.T (Fin.cons (Pi.single i 1) (Fin.cons w U)) = 0) :
    ∃ t, ∀ j, (∃ x ∈ D.K r, D.L i x = r i ∧ D.L j x = r j) → D.L j t = w j := by
  obtain ⟨e,he,h⟩ := p.facet_representation ⟨r,hr⟩ i
  have a := facet_family he
  obtain ⟨s,hs,hk⟩ := Fan.shrink hr w
  have hp := p.facet_preserve i hr hw a (facetFactor_pos e) h
  have hb : (2:ℝ)⁻¹ • (r+(r - s • w)) = r - (s/2) • w := by
    funext j
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have hm := D.scale (D.add hr hk) (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [hb] at hm
  obtain ⟨z,hz⟩ := facet_translation a hr hk (hp s hk) (by rw [hb]; exact hp _ hm)
  refine ⟨(-s⁻¹) • e ((r - s • w) i - r i,z),?_⟩
  intro j hj
  rw [map_smul,smul_eq_mul,facet_matching he hr hk hz j hj,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end AlgebraicLifting.LogConcave.ChamberPolar
