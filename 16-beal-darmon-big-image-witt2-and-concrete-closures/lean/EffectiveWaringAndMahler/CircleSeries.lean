import Mathlib
import EffectiveWaringAndMahler.MinorArcBounds
import EffectiveWaringAndMahler.PowerLists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.CircleSeries

def orderedCount (d s n P : ℕ) :=
  (Finset.univ.filter fun x : Fin s → Fin P => Interfaces.sumAt x d = n).card

noncomputable def relativeCount (d s n P : ℕ) : ℝ :=
  (orderedCount d s n P : ℝ) / (P : ℝ)^(s-d)

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

noncomputable def completeSum (d q a : ℕ) : ℂ :=
  ∑ x ∈ Finset.range q, phase ((a:ℝ)*x^d/q)

noncomputable def singularSeries (d s n : ℕ) : ℝ :=
  (∑' j : ℕ, ∑ a ∈ Finset.range (j+1) with a.Coprime (j+1),
    (completeSum d (j+1) a / (j+1:ℂ))^s * phase (-((n:ℝ)*a/(j+1)))).re

noncomputable def prediction (d s n P : ℕ) : ℝ :=
  Real.Gamma (1+1/(d:ℝ))^s / Real.Gamma ((s:ℝ)/d) *
    singularSeries d s n * (n:ℝ)^((s:ℝ)/d-1) / (P:ℝ)^(s-d)

/-- Major arcs are the narrow classical arcs. The intermediate region is
the difference between the broad major arcs and the narrow ones. -/
structure Dissection (d s : ℕ) (P : ℕ → ℕ) (I : ℕ → ℕ → ℝ) where
  grows : Filter.Tendsto P Filter.atTop Filter.atTop
  root : ∀ n, P n ^ d ≤ n ∧ n < (P n + 1)^d
  major : ℕ → ℝ
  middle : ℕ → ℝ
  remainder : ℕ → ℝ
  orthogonality : ∀ n, relativeCount d s n (P n) = major n + middle n + remainder n
  triangle : ∀ n, |remainder n| ≤ I s n
  majorEstimate : Filter.Tendsto (fun n => major n - prediction d s n (P n))
    Filter.atTop (nhds 0)
  middleEstimate : d*(d-1)+2 < s → Filter.Tendsto middle Filter.atTop (nhds 0)

theorem asymptoticFromArcs (vm : Interfaces.VinogradovMeanValue) {d m s : ℕ}
    (hd : 3 ≤ d) (hm : m < d) (hs : ArcExponents.strictSaving d m s)
    {P : ℕ → ℕ} {I : ℕ → ℕ → ℝ} (A : MinorArcBounds.BroadArcs d m P I)
    (B : Dissection d s P I) :
    Filter.Tendsto (fun n => relativeCount d s n (P n) - prediction d s n (P n))
      Filter.atTop (nhds 0) := by
  have hr : Filter.Tendsto B.remainder Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' _ (MinorArcBounds.broadDecay vm hd B.grows A hs)
    exact Filter.Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact B.triangle n
  have ht := (B.majorEstimate.add (B.middleEstimate
    (ArcExponents.enoughForOuter hm hs))).add hr
  rw [zero_add,zero_add] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [B.orthogonality]
  ring

theorem countToList {d s n P : ℕ} (h : 0 < relativeCount d s n P) :
    PowerLists.represents d s n := by
  have hp : 0 < orderedCount d s n P := by
    by_contra! hn
    simp [relativeCount, Nat.eq_zero_of_le_zero hn] at h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  refine ⟨List.ofFn fun j => (x j).val+1,by simp,?_⟩
  rw [PowerLists.totalPower,List.map_ofFn,List.sum_ofFn]
  exact (Finset.mem_filter.mp hx).2

theorem eventuallyRepresented {d s : ℕ} {P : ℕ → ℕ}
    (ht : Filter.Tendsto (fun n => relativeCount d s n (P n) - prediction d s n (P n))
      Filter.atTop (nhds 0))
    (localMain : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ prediction d s n (P n)) :
    PowerLists.eventual d s := by
  obtain ⟨c,hc,hp⟩ := localMain
  apply Filter.eventually_atTop.mp
  filter_upwards [hp,ht.eventually_const_lt (neg_lt_zero.mpr hc)] with n hn hh
  exact countToList (P := P n) (by linarith)

/-- A distinct, single-degree critical moment input with auxiliary
degree b. The full Vinogradov system does not give this estimate. -/
noncomputable def singleMoment (d X : ℕ) : ℝ :=
  ((Finset.univ.filter fun z : (Fin d → Fin X) × (Fin d → Fin X) =>
    Interfaces.sumAt z.1 d = Interfaces.sumAt z.2 d).card : ℝ) / (X : ℝ)^d

structure SingleDegreeMoments (d : ℕ) (P : ℕ → ℕ) : Prop where
  bounds : ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in Filter.atTop,
    singleMoment d (P n) ≤ C*(P n : ℝ)^((2:ℝ)/b)

theorem singleMomentDecay {d : ℕ} {P : ℕ → ℕ} {error : ℕ → ℝ}
    (hp : Filter.Tendsto P Filter.atTop Filter.atTop) (h : SingleDegreeMoments d P)
    {σ : ℝ} (hs : 0 < σ)
    (hw : ∀ᶠ n in Filter.atTop, |error n| ≤ singleMoment d (P n) / (P n : ℝ)^σ) :
    Filter.Tendsto error Filter.atTop (nhds 0) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max 2 (2/σ))
  have hb2 : 2 < (b:ℝ) := lt_of_le_of_lt (le_max_left _ _) hb
  have ht : 0 < σ-2/(b:ℝ) := by
    have h1 := (div_lt_iff₀ hs).mp (lt_of_le_of_lt (le_max_right _ _) hb)
    rw [sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<b)]
    linarith
  obtain ⟨C,_,hc⟩ := h.bounds b (by exact_mod_cast hb2.le)
  have hg : Filter.Tendsto (fun n => (P n:ℝ)^(σ-2/(b:ℝ))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop.comp hp)
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (a := C) hg)
  filter_upwards [hw,hc,hp.eventually (Filter.eventually_gt_atTop 0)] with n hn hm hN
  rw [Real.norm_eq_abs]
  refine hn.trans ((div_le_div_of_nonneg_right hm (by positivity)).trans ?_)
  rw [Real.rpow_sub (by positivity),div_div_eq_mul_div]

end EffectiveWaringAndMahler.CircleSeries

#print axioms EffectiveWaringAndMahler.CircleSeries.asymptoticFromArcs
#print axioms EffectiveWaringAndMahler.CircleSeries.countToList
#print axioms EffectiveWaringAndMahler.CircleSeries.eventuallyRepresented
#print axioms EffectiveWaringAndMahler.CircleSeries.singleMomentDecay
