import PoissonMaster.SchurRay
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def cutoff (r A ε : ℝ) := (Ioi ε).indicator (fun x => A*(r-x))

theorem cutoff_int {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (A : ℝ) :
    IntervalIntegrable (cutoff r A ε) volume 0 r ∧
    (∫ x in 0..r, cutoff r A ε x) = A*(max (r-ε) 0)^2/2 := by
  have hc : Continuous (fun x => A*(r-x)) := by fun_prop
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.le]
    exact hc.integrableOn_Icc.indicator measurableSet_Ioi
  rw [intervalIntegral.integral_of_le hr.le,cutoff,setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi,max_eq_right hε.le]
  rcases le_total ε r with h|h
  · have hi : IntervalIntegrable (fun t : ℝ => t) volume ε r := continuous_id.intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, smul_eq_mul,integral_id,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [Ioc_eq_empty_of_le h,max_eq_right (sub_nonpos.mpr h)]
    simp

theorem flat_edge {c ε : ℝ} {n : ℕ} (hε : 0 < ε) (z : Coord n) :
    let p := flat c ε n z
    let f := nextLayer (flat c ε) n z
    outgoing p f = cutoff p.r (2*c*p.c^2) ε ∧
    (fun x => x^2 * mass (f x)) = cutoff p.r (c^2*p.c^2) ε := by
  dsimp only
  constructor
  · ext x
    rw [outgoing,nextLayer,flat_insert,edgeValue]
    change x*(∫ _t in -((flat c ε n z).r-x)..((flat c ε n z).r-x),
      ((flat c ε n z).c+(0+0)/2)*(flatFactor c ε x*(flat c ε n z).c+0)) = _
    rw [intervalIntegral.integral_const,smul_eq_mul,cutoff]
    by_cases hx : ε < x
    · rw [indicator_of_mem (show x ∈ Ioi ε from hx),flatFactor,ite_eq_left hx]
      have hp := hε.trans hx
      field_simp
      ring
    · rw [indicator_of_notMem (show x ∉ Ioi ε from hx),flatFactor,ite_eq_right hx]
      ring
  · ext x
    rw [nextLayer,flat_insert,const_mass,cutoff]
    by_cases hx : ε < x
    · rw [indicator_of_mem (show x ∈ Ioi ε from hx),flatFactor,ite_eq_left hx]
      have hp := hε.trans hx
      rw [show (flat c ε n z).r = 1-total z from rfl]
      field_simp
      ring
    · rw [indicator_of_notMem (show x ∉ Ioi ε from hx),flatFactor,ite_eq_right hx]
      ring

theorem flat_step {c ε : ℝ} {n : ℕ} (hε : 0 < ε) (z : Coord n) (hz : z ∈ simplex n) :
    WallStep (flat c ε n z) (nextLayer (flat c ε) n z) := by
  have hp := flat_regular c ε z hz
  have hr : 0 < (flat c ε n z).r := sub_pos.mpr hp.range.2
  refine ⟨hp,?_,?_,?_,?_,?_⟩
  · intro x _
    exact total_insert 0 x z
  · intro x hx
    exact flat_regular c ε _ ((insert_mem 0 x z).mpr ⟨hz,hx⟩)
  · intro x _
    exact intervalIntegrable_const
  · rw [(flat_edge (c := c) hε z).1]
    exact (cutoff_int hr hε _).1
  · rw [(flat_edge (c := c) hε z).2]
    exact (cutoff_int hr hε _).1

theorem flat_gain (κ c : ℝ) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (z : Coord n) (hz : z ∈ simplex n) :
    let p := flat c ε n z
    noPenalty κ p (nextLayer (flat c ε) n z) =
      p.c^2 * (κ*(1-total z)^2 + c*(max (1-total z-ε) 0)^2) := by
  dsimp only
  have hr : 0 < (flat c ε n z).r := sub_pos.mpr hz.2
  rw [noPenalty,(flat_edge hε z).1,(cutoff_int hr hε _).2,show (flat c ε n z).r = 1-total z from rfl]
  ring

theorem flat_gain_converges (κ c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Converges (flat c ε) (noPenalty κ) := by
  apply flat_converges hε (φ := fun y => κ*(1-y)^2+c*(max (1-y-ε) 0)^2) (by fun_prop)
  exact fun _ z hz => flat_gain κ c hε z hz

theorem flat_debit {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {n : ℕ} (z : Coord n) (hz : z ∈ simplex n) :
    let p := flat c ε n z
    debit (paid c) p (nextLayer (flat c ε) n z) = c*p.c^2 * (max (1-total z-ε) 0)^2/2 := by
  dsimp only
  have hr : 0 < (flat c ε n z).r := sub_pos.mpr hz.2
  rw [paid_debit (flat_step hε z hz), intervalIntegral.integral_div,
      (flat_edge hε z).2, (cutoff_int hr hε _).2,show (flat c ε n z).r = 1-total z from rfl]
  field_simp

theorem flat_local {κ ε : ℝ} (hk : 0 < κ) (hε : 0 < ε) {n : ℕ} (z : Coord n) (hz : z ∈ simplex n) :
    let p := flat (wall κ) ε n z
    let f := nextLayer (flat (wall κ) ε) n z
    (1/wall κ-wall κ*ε)*mass p + debit (paid (wall κ)) p f ≤
      noPenalty κ p f + receive (paid (wall κ)) p f := by
  dsimp only
  let c := wall κ
  have hc : 0 < c := (wallRoot κ hk).1
  have hr : 0 < 1-total z := sub_pos.mpr hz.2
  have hmax : (1-total z)^2-2*ε*(1-total z) ≤ (max (1-total z-ε) 0)^2 := by
    rcases le_total 0 (1-total z-ε) with h|h
    · rw [max_eq_left h]
      linarith only [sq_nonneg ε]
    · rw [max_eq_right h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le h,mul_pos hε hr]
  have hw := budget κ (total z) hk
  have hi : (1/c-c*ε)*(1-total z)+c*(max (1-total z-ε) 0)^2/2 ≤
      κ*(1-total z)^2+c*(max (1-total z-ε) 0)^2+total z/c*(1-total z) := by
    change κ*(1-total z)+total z/c+c*(1-total z)/2 = 1/c at hw
    linarith only [mul_le_mul_of_nonneg_left hmax hc.le,congrArg (fun w => w*(1-total z)) hw]
  have he (p : Layer) (f : ℝ → Layer) :
      receive (paid c) p f = p.s/c*mass p := by
    unfold receive paid
    split
    · rename_i h; rw [h,zero_div,zero_mul]
    · rfl
  change (1/c-c*ε)*mass (flat c ε n z) + debit (paid c) (flat c ε n z) (nextLayer (flat c ε) n z)
    ≤ noPenalty κ (flat c ε n z) (nextLayer (flat c ε) n z) +
      receive (paid c) (flat c ε n z) (nextLayer (flat c ε) n z)
  rw [he,flat_debit hc hε z hz,flat_gain κ c hε z hz,flat_mass,(flat_symmetric c ε).index]
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (flat c ε n z).c)]

theorem negative_converges {F : Family} {A : Payoff} (h : Converges F A) :
    Converges F (fun p f => - A p f) := by
  have he (n : ℕ) : level F (fun p f => -A p f) n = -level F A n := by
    ext z; simp only [Pi.neg_apply,level,mul_neg]
  constructor
  · intro n; rw [he]; exact (h.integrable n).neg
  · have hi : principal F (fun p f => -A p f) = fun n => -principal F A n := by
      ext n; simp only [principal,level,mul_neg,integral_neg]
    rw [hi]
    exact h.summable.neg

theorem flat_lower {κ ε : ℝ} (hk : 0 < κ) (hε : 0 < ε) :
    (1/wall κ-wall κ*ε)*series (flat (wall κ) ε) volumeMass ≤
      series (flat (wall κ) ε) (noPenalty κ) := by
  let c := wall κ
  have hsub : Converges (flat c ε) (receive (fun p => -paid c p)) := by
    have he : receive (fun p => -paid c p) = fun p f => -receive (paid c) p f := by
      ext p f; unfold receive; split <;> simp
    rw [he]
    exact negative_converges (flat_paid c hε)
  have ht := assembly (M := -(1/c-c*ε)) (flat_symmetric c ε) (flat_mass_converges c hε)
      (negative_converges (flat_gain_converges κ c hε)) hsub (by
        intro n z hz
        have he := flat_local hk hε z hz
        change (1/c-c*ε)*mass (flat c ε n z) + debit (paid c) (flat c ε n z) (nextLayer (flat c ε) n z)
          ≤ noPenalty κ (flat c ε n z) (nextLayer (flat c ε) n z) +
            receive (paid c) (flat c ε n z) (nextLayer (flat c ε) n z) at he
        dsimp only [receive,debit] at he ⊢
        simp only [mul_neg,intervalIntegral.integral_neg]
        by_cases hzz : (flat c ε n z).s = 0 <;>
          simp only [hzz,↓reduceIte] at he ⊢ <;> linarith only [he])
  have hn : series (flat c ε) (fun p f => -noPenalty κ p f) = -series (flat c ε) (noPenalty κ) := by
    simp only [series,principal,level,mul_neg,integral_neg,tsum_neg]
  rw [hn,neg_mul,neg_le_neg_iff] at ht
  exact ht

/-- Every bandwidth strictly above the wall has a finite, explicitly cut off
flat family with positive surplus. -/
theorem flat_surplus {κ b : ℝ} (hk : 0 < κ) (hb : wall κ < b) :
    ∃ ε : ℝ, 0 < ε ∧
      0 < series (flat (wall κ) ε) volumeMass ∧
      series (flat (wall κ) ε) volumeMass < b*series (flat (wall κ) ε) (noPenalty κ) := by
  let c := wall κ
  have hc : 0 < c := (wallRoot κ hk).1
  have hb' := hc.trans hb
  let ε := (b-c)/(2*b*c^2)
  have hε : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
  have hmain : 1 < b*(1/c-c*ε) := by
    unfold ε
    field_simp
    change c < b at hb
    linarith
  have hG := flat_mass_positive c hε
  refine ⟨ε,hε,hG,?_⟩
  have hl := flat_lower hk hε
  unfold c at *
  linarith only [mul_le_mul_of_nonneg_left hl hb'.le,mul_lt_mul_of_pos_right hmain hG]

/-- Sharpness in the entire class of convergent symmetric layer families. -/
theorem surplus_iff {κ b : ℝ} (hk : 0 < κ) (hb : 0 ≤ b) :
    (∃ F : Family, Symmetric F ∧
      (∀ (n : ℕ) (z : Coord n), z ∈ simplex n → WallStep (F n z) (nextLayer F n z)) ∧
      Converges F volumeMass ∧ Converges F (noPenalty κ) ∧
      Converges F (receive (paid (wall κ))) ∧
      0 < series F volumeMass ∧ series F volumeMass < b*series F (noPenalty κ)) ↔ wall κ < b := by
  constructor
  · rintro ⟨F,h,ht,hg,ha,hi,hG,hs⟩
    have hu := continuousWall hk h ht hg ha hi
    have hle := hs.trans_le (mul_le_mul_of_nonneg_left hu hb)
    rw [← mul_div_assoc,lt_div_iff₀ (wallRoot _ hk).1,mul_comm (series F volumeMass)] at hle
    exact (mul_lt_mul_iff_left₀ hG).mp hle
  · intro h
    obtain ⟨ε,hε,hG,hs⟩ := flat_surplus hk h
    exact ⟨flat (wall κ) ε,flat_symmetric _ _,fun _ z hz => flat_step hε z hz,
      flat_mass_converges _ hε,flat_gain_converges _ _ hε,flat_paid _ hε,hG,hs⟩

end PoissonMaster.Schur
