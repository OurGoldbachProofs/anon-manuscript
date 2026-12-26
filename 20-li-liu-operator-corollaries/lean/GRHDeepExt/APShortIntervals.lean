module

public import GRHDeepExt.APSelberg

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHDeep MeasureTheory Set Filter
open scoped Classical Topology

/-- Starts of prime-free AP windows, with a closed range for the start. -/
def emptyAP (q a : ℕ) (A B H : ℝ) : Set ℝ :=
  {x ∈ Icc A B | ¬ ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p:ℝ) ≤ x+H}

def missed (q : ℕ) (X H x : ℝ) : Finset ℕ :=
  (reduced q).filter fun a => x ∈ emptyAP q a X (2*X) H

/-- At least t classes miss a prime. In particular t = 1 tests simultaneous coverage. -/
def badStarts (q : ℕ) (X H t : ℝ) : Set ℝ := {x | t ≤ ((missed q X H x).card : ℝ)}

namespace Progression
variable {q a : ℕ} {A B h t : ℝ}

lemma empty_measurable (q a : ℕ) (A B h : ℝ) : MeasurableSet (emptyAP q a A B h) := by
  have he : emptyAP q a A B h = Icc A B ∩
      (⋃ p : ℕ, ⋃ _ : p.Prime ∧ p % q = a % q, Ico ((p:ℝ)-h) p)ᶜ := by
    ext x
    simp only [emptyAP,mem_ofPred_eq,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_Ico,
      exists_prop,sub_le_iff_le_add]
    grind
  rw [he]
  exact measurableSet_Icc.inter (MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_Ico).compl

lemma empty_finite (q a : ℕ) (A B h : ℝ) : volume (emptyAP q a A B h) ≠ ⊤ :=
  ne_of_lt ((measure_mono (show emptyAP q a A B h ⊆ Icc A B from
    fun _ hx => hx.1)).trans_lt measure_Icc_lt_top)

lemma unchanged {x : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (he : x ∈ emptyAP q a A B h) :
    thetaAP q a (x+h) - thetaAP q a x = 0 := by
  unfold thetaAP mass
  rw [increment (show x ≤ x+h by linarith)]
  refine Finset.sum_eq_zero fun n hn => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
  by_cases hc : (n:ZMod q) = a
  · have hp : ¬ n.Prime := fun hp => he.2 ⟨n,hp,(ZMod.natCast_eq_natCast_iff' _ _ _).mp hc,
      (Nat.floor_lt hx).mp hl,(Nat.le_floor_iff (add_nonneg hx hh)).mp hu⟩
    simp [weight,hp]
  simp [hc]

lemma empty_energy (q a : ℕ) (hA : 0 ≤ A) (hab : A ≤ B) (hh : 0 ≤ h) :
    volume.real (emptyAP q a A B h) * (h / q.totient)^2 ≤
      ∫ x in A..B, (thetaAP q a (x+h) - thetaAP q a x - h/q.totient)^2 := by
  have hs : emptyAP q a A B h ⊆ Icc A B := fun _ hx => hx.1
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (Local.square_int (mass_mono true q a) hab h (h/q.totient))
  have hlo := setIntegral_ge_of_const_le (c := (h/q.totient)^2) (empty_measurable q a A B h)
    (empty_finite q a A B h) (fun x hx => by
      change _ ≤ (thetaAP q a (x+h) - thetaAP q a x - h/q.totient)^2
      rw [unchanged (hA.trans hx.1.1) hh hx]; simp) (hi.mono_set hs)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hlo.trans (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => hs hx))

lemma count_measure (q : ℕ) (X h : ℝ) (ht : 0 < t) :
    volume.real (badStarts q X h t) * t ≤
      ∑ a ∈ reduced q, volume.real (emptyAP q a X (2*X) h) := by
  let f (a : ℕ) : ℝ → ℝ := (emptyAP q a X (2*X) h).indicator (fun _ => 1)
  let F (x : ℝ) := ∑ a ∈ reduced q, f a x
  have he (x : ℝ) : F x = ((missed q X h x).card:ℝ) := by
    simp [F,f,Set.indicator,missed]
  have hi (a : ℕ) (_ : a ∈ reduced q) : Integrable (f a) volume :=
    (integrable_indicator_iff (empty_measurable q a X (2*X) h)).mpr
      (integrableOn_const (empty_finite _ _ _ _ _))
  have hi' : Integrable F volume := integrable_finsetSum _ hi
  have hm : MeasurableSet (badStarts q X h t) := by
    simp only [badStarts,← he]
    have hf : Measurable F := by
      unfold F
      exact Finset.measurable_fun_sum _ fun a _ =>
        measurable_const.indicator (empty_measurable q a X (2*X) h)
    exact measurableSet_le measurable_const hf
  have hs : badStarts q X h t ⊆ Icc X (2*X) := by
    intro x hx
    have hc : 0 < (missed q X h x).card := Nat.cast_pos.mp (ht.trans_le hx)
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hc
    exact (Finset.mem_filter.mp ha).2.1
  refine (setIntegral_ge_of_const_le hm (ne_of_lt ((measure_mono hs).trans_lt measure_Icc_lt_top))
    (fun x hx => show t ≤ F x by rw [he]; exact hx) hi'.integrableOn).trans ?_
  refine (setIntegral_le_integral hi' (Eventually.of_forall fun x => by
    rw [he]; exact Nat.cast_nonneg _)).trans ?_
  unfold F
  rw [integral_finsetSum _ hi]
  exact le_of_eq (Finset.sum_congr rfl fun a _ => by
    unfold f
    rw [integral_indicator (empty_measurable q a X (2*X) h)]
    simp)

end Progression

theorem ap_empty_pairs (hg : PrimitiveGRH) (X H : ℝ) (q : ℕ) (hX : 4 ≤ X)
    (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) (hh : 1 ≤ H) (hu : H ≤ X) :
    (∑ a ∈ reduced q, volume.real (emptyAP q a X (2*X) H)) * H ≤
      10^41 * (q.totient:ℝ)^2 * X * Real.log (3*X)^2 := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have he := (Finset.sum_le_sum (s := reduced q) (fun a _ =>
    Progression.empty_energy q a (by linarith : 0 ≤ X) (by linarith : X ≤ 2*X)
      (by linarith : 0 ≤ H))).trans (ap_selberg_primes hg X H q hX hq hqX hh hu)
  rw [← Finset.sum_mul,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_right _ (by linarith : 0 < H)
  linarith only [he]

theorem ap_bad_starts (hg : PrimitiveGRH) (X H t : ℝ) (q : ℕ) (hX : 4 ≤ X)
    (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) (hh : 1 ≤ H) (hu : H ≤ X) (ht : 0 < t) :
    volume.real (badStarts q X H t) * t * H ≤
      10^41 * (q.totient:ℝ)^2 * X * Real.log (3*X)^2 :=
  (mul_le_mul_of_nonneg_right (Progression.count_measure q X H ht)
    (by linarith)).trans (ap_empty_pairs hg X H q hX hq hqX hh hu)

namespace Progression

lemma limit (hg : PrimitiveGRH) (q : ℝ → ℕ) (H t D : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c)
    (hsize : ∀ᶠ X in atTop, 1 ≤ q X ∧ (q X:ℝ) ≤ X ∧ H X ≤ X)
    (hsplit : ∀ X, 1 ≤ q X → 0 < t X ∧ 1 ≤ D X ∧
      t X * D X = c * ((q X).totient:ℝ)^2)
    (hH : Tendsto (fun X => H X / (D X * Real.log (3*X)^2)) atTop atTop) :
    Tendsto (fun X => volume.real (badStarts (q X) X (H X) (t X)) / X) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hH.const_div_atTop (10^41/c)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
    exact div_nonneg measureReal_nonneg hX
  filter_upwards [eventually_ge_atTop (4:ℝ), hH.eventually_ge_atTop 1, hsize] with X hX h hs
  obtain ⟨ht,hd,he⟩ := hsplit X hs.1
  have hx : 0 < X := by linarith
  have hl : 1 ≤ Real.log (3*X) := one_le_log (by linarith)
  have hb := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hl (n := 2))
  have hh := hb.trans ((one_le_div (zero_lt_one.trans_le hb)).mp h)
  have hp := zero_lt_one.trans_le hh
  have hw := ap_bad_starts hg X (H X) (t X) (q X) hX hs.1 hs.2.1 hh hs.2.2 ht
  rw [div_div_eq_mul_div]
  apply le_of_mul_le_mul_right _ ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hx hp]
  calc
    _ ≤ _ := hw
    _ = _ := by rw [show ((q X).totient:ℝ)^2 = t X * D X / c by rw [he]; field_simp]; ring

end Progression

/-- Almost every start sees more than a 1-δ fraction of the reduced classes.
Both the modulus and the length can vary with X. -/
theorem almost_all_ap_fraction (hg : PrimitiveGRH) (q : ℝ → ℕ) (H : ℝ → ℝ)
    (δ : ℝ) (hd : 0 < δ)
    (hs : ∀ᶠ X in atTop, 1 ≤ q X ∧ (q X:ℝ) ≤ X ∧ H X ≤ X)
    (hh : Tendsto (fun X => H X / ((q X).totient * Real.log (3*X)^2)) atTop atTop) :
    Tendsto (fun X => volume.real (badStarts (q X) X (H X) (δ * (q X).totient)) / X)
      atTop (𝓝 0) := by
  refine Progression.limit hg q H _ (fun X => (q X).totient) δ hd hs ?_ hh
  intro X hq
  have ht : (1:ℝ) ≤ (q X).totient := by exact_mod_cast Nat.totient_pos.mpr hq
  exact ⟨by positivity,ht,by ring⟩

/-- Simultaneous coverage of every reduced class costs a second totient factor. -/
theorem almost_all_ap_all (hg : PrimitiveGRH) (q : ℝ → ℕ) (H : ℝ → ℝ)
    (hs : ∀ᶠ X in atTop, 1 ≤ q X ∧ (q X:ℝ) ≤ X ∧ H X ≤ X)
    (hh : Tendsto (fun X => H X / (((q X).totient:ℝ)^2 * Real.log (3*X)^2)) atTop atTop) :
    Tendsto (fun X => volume.real (badStarts (q X) X (H X) 1) / X) atTop (𝓝 0) := by
  refine Progression.limit hg q H _ (fun X => ((q X).totient:ℝ)^2) 1 zero_lt_one hs ?_ hh
  intro X hq
  exact ⟨zero_lt_one, one_le_pow₀ (by exact_mod_cast Nat.totient_pos.mpr hq), rfl⟩

end
end GRHDeepExt
