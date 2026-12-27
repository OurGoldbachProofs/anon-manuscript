import Mathlib
import EffectiveWaringAndMahler.Interfaces
import EffectiveWaringAndMahler.ArcExponents

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.MinorArcBounds

/-- P is the summation length. B measures a small power loss, V is
the normalized Weyl supremum, H and L are normalized absolute moments.
M is the moment at the desired exponent on the smaller arcs. -/
theorem interpolateSaving {P B V H L M : ℝ} {m t : ℕ}
    (hp : 0 < P) (hb : 1 ≤ B) (hv : 0 ≤ V) (hh : 0 ≤ H) (hl : 0 ≤ L)
    (ht : 1 ≤ t) (h1 : V*B^(3*m+4) ≤ 1)
    (h2 : P*H ≤ B^3) (h3 : L ≤ B*P^m)
    (h4 : M^(m+1) ≤ V^t*H^m*L) : B*M^(m+1) ≤ 1 := by
  have pb : 0 < B := by linarith
  have hv1 : V ≤ 1 := (le_mul_of_one_le_right hv (one_le_pow₀ hb)).trans h1
  have hv2 : V^t ≤ V := by simpa using pow_le_pow_of_le_one hv hv1 ht
  calc
    _ ≤ B*(V*H^m*(B*P^m)) := by
      apply mul_le_mul_of_nonneg_left (h4.trans _) pb.le
      gcongr
    _ = V*B^2*(P*H)^m := by ring
    _ ≤ V*B^2*(B^3)^m := by gcongr
    _ = V*B^(3*m+2) := by ring
    _ ≤ V*B^(3*m+4) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) hv
    _ ≤ 1 := h1

theorem decayOfPower {a b : ℕ → ℝ} {m : ℕ}
    (ha : ∀ᶠ n in Filter.atTop, 0 ≤ a n)
    (hb : Filter.Tendsto b Filter.atTop Filter.atTop)
    (h : ∀ᶠ n in Filter.atTop, b n * (a n)^(m+1) ≤ 1) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [ha,h,hb.eventually (Filter.eventually_gt_atTop (1 / δ^(m+1)))] with n hn he hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  by_contra! hc
  have hg := (div_lt_iff₀ (by positivity : 0 < δ^(m+1))).mp hl
  exact hg.not_ge (le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hδ.le hc _) (le_trans (by positivity) hl.le : 0 ≤ b n)) he)

noncomputable def inflation (P : ℕ → ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  ((2*P n:ℕ):ℝ)^ε

/-- The shift estimate retains the complete critical moment at length 2P. -/
theorem criticalTransfer (vm : Interfaces.VinogradovMeanValue)
    {d : ℕ} (hd : 3 ≤ d) {P : ℕ → ℕ}
    (hp : Filter.Tendsto P Filter.atTop Filter.atTop) {H : ℕ → ℝ}
    {ε : ℝ} (he : 0 < ε)
    (shift : ∀ᶠ n in Filter.atTop,
      P n * H n * ((2*P n:ℕ):ℝ)^Interfaces.triangularWeight d ≤
        inflation P ε n * Interfaces.vinogradovCount (Interfaces.triangularWeight d) d (2*P n)) :
    ∀ᶠ n in Filter.atTop, P n * H n ≤ (inflation P ε n)^3 := by
  have hK : 1 ≤ Interfaces.triangularWeight d := by
    have ht := Interfaces.twiceWeight d
    nlinarith
  obtain ⟨C,_,hc⟩ := vm.diagonal _ _ (by omega : 1 ≤ d) hK le_rfl ε he
  have hq : Filter.Tendsto (fun n => ((2*P n : ℕ):ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (f := P) (g := fun n => 2*P n)
      (by intro n;omega) hp)
  have hB : Filter.Tendsto (inflation P ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop he).comp hq
  filter_upwards [shift,hB.eventually (Filter.eventually_ge_atTop C),
    hp.eventually (Filter.eventually_ge_atTop 1)] with n h hC hN
  have hpos : 0 < ((2*P n:ℕ):ℝ) := by positivity
  have hbp : 0 ≤ inflation P ε n := by unfold inflation;positivity
  have hm := hc (2*P n) (by omega)
  apply le_of_mul_le_mul_right _ (pow_pos hpos (Interfaces.triangularWeight d))
  refine h.trans ((mul_le_mul_of_nonneg_left hm hbp).trans ?_)
  let Q := ((2*P n:ℕ):ℝ)^Interfaces.triangularWeight d
  change inflation P ε n * (C * Q * inflation P ε n) ≤ inflation P ε n ^ 3 * Q
  have hQ : 0 ≤ Q := by unfold Q;positivity
  calc
    _ ≤ inflation P ε n * (inflation P ε n * Q * inflation P ε n) := by gcongr
    _ = _ := by ring

/-- Separate estimates for the broad minor arcs, each in the normalization
P^d times the integral of a power of the absolute normalized Weyl sum. -/
structure BroadArcs (d m : ℕ) (P : ℕ → ℕ) (I : ℕ → ℕ → ℝ) where
  epsilon : ℝ
  positiveLoss : 0 < epsilon
  supRatio : ℕ → ℝ
  signs : ∀ n, 0 ≤ supRatio n ∧ ∀ j, 0 ≤ I j n
  weyl : ∀ᶠ n in Filter.atTop, supRatio n * inflation P epsilon n ^ (3*m+4) ≤ 1
  shift : ∀ᶠ n in Filter.atTop, P n * I (ArcExponents.highMoment d) n *
    ((2*P n:ℕ):ℝ)^Interfaces.triangularWeight d ≤
      inflation P epsilon n * Interfaces.vinogradovCount (Interfaces.triangularWeight d) d (2*P n)
  sparse : ∀ᶠ n in Filter.atTop,
    I (ArcExponents.lowMoment d m) n ≤ inflation P epsilon n * (P n:ℝ)^m
  holder : ∀ s t : ℕ, s*(m+1) = m*ArcExponents.highMoment d + ArcExponents.lowMoment d m + t →
    ∀ n, I s n ^ (m+1) ≤ supRatio n ^ t * I (ArcExponents.highMoment d) n ^ m *
      I (ArcExponents.lowMoment d m) n

theorem broadDecay (vm : Interfaces.VinogradovMeanValue) {d m s : ℕ} (hd : 3 ≤ d)
    {P : ℕ → ℕ} {I : ℕ → ℕ → ℝ} (hp : Filter.Tendsto P Filter.atTop Filter.atTop)
    (A : BroadArcs d m P I) (hs : ArcExponents.strictSaving d m s) :
    Filter.Tendsto (I s) Filter.atTop (nhds 0) := by
  have hq : Filter.Tendsto (fun n => ((2*P n : ℕ):ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (f := P) (g := fun n => 2*P n)
      (by intro n;omega) hp)
  have hB : Filter.Tendsto (inflation P A.epsilon) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop A.positiveLoss).comp hq
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hs)
  have ht1 : 1 ≤ t := by unfold ArcExponents.strictSaving at hs;omega
  apply decayOfPower (m := m) (Filter.Eventually.of_forall fun n => (A.signs n).2 s) hB
  filter_upwards [criticalTransfer vm hd hp A.positiveLoss A.shift,A.sparse,A.weyl,
    hp.eventually (Filter.eventually_gt_atTop 0),hB.eventually (Filter.eventually_ge_atTop 1)]
    with n h1 h2 h3 h4 h5
  exact interpolateSaving (by exact_mod_cast h4 : (0:ℝ) < P n) h5 (A.signs n).1
    ((A.signs n).2 _) ((A.signs n).2 _) ht1 h3 h1 h2 (A.holder s t ht n)

end EffectiveWaringAndMahler.MinorArcBounds

#print axioms EffectiveWaringAndMahler.MinorArcBounds.interpolateSaving
#print axioms EffectiveWaringAndMahler.MinorArcBounds.decayOfPower
#print axioms EffectiveWaringAndMahler.MinorArcBounds.criticalTransfer
#print axioms EffectiveWaringAndMahler.MinorArcBounds.broadDecay
