module
public import InterlacingAndEntropy.MixedIteration

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Mixed

open Matrix Filter Topology
open scoped ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]

theorem lower (l : List (Matrix V V ℂ)) {ε t c x : ℝ}
    (hl : ∀ A ∈ l, A.PosSemidef) (hb : ∀ A ∈ l, A.trace.re ≤ ε) (hi : l.sum = 1)
    (ht : 0 < t) (hc : 0 < c) (hs : c < 1) (hd : 1 / t + c ≤ 1)
    (hx : 0 < x - t) (he : ε < c * (x - t)) :
    (1-c)^l.length * (x-t)^(Fintype.card V) ≤
      (mixed l ((x:ℂ) • (1 : Matrix V V ℂ))).re := by
  let u (s : ℝ) := x - t * (1 + l.length * s)
  have hu : Continuous u := by unfold u; fun_prop
  let M := (x:ℂ) • (1 : Matrix V V ℂ)
  let f (s : ℝ) := (1-c)^l.length * (u s)^(Fintype.card V)
  let g (s : ℝ) := (mixed (l.map (bump s)) M).re
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := Complex.continuous_re.comp
    (fold_cont l M (F := Matrix.det) (mixed_algebraic []))
  have e : u 0 = x-t := by simp [u]
  have h0 : 0 < u 0 := e.symm ▸ hx
  have h1 : 0 < c * u 0 - (ε + 0 * Fintype.card V) := by simpa [e] using sub_pos.mpr he
  have h2 : Continuous (fun s : ℝ => c * u s - (ε + s * Fintype.card V)) := by fun_prop
  have h3 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hh : f ≤ᶠ[𝓝[>] (0:ℝ)] g := by
    filter_upwards [h3, (hu.tendsto 0).eventually (eventually_gt_nhds h0)
      |>.filter_mono nhdsWithin_le_nhds, (h2.tendsto 0).eventually (eventually_gt_nhds h1)
      |>.filter_mono nhdsWithin_le_nhds] with s hpos hu' htrace
    have hp : ∀ A ∈ l.map (bump s), A.PosDef := by
      intro A ha
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
      rw [bump, add_comm]
      exact (scale_pd PosDef.one hpos).add_posSemidef (hl _ hB)
    have ht' : ∀ A ∈ l.map (bump s), A.trace.re < c * u s := by
      intro A ha
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
      simp only [bump, trace_add, trace_smul, smul_eq_mul, trace_one, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, sub_zero]
      linarith [hb _ hB]
    have hi' := (iterate _ hu' ht hc hs hd hp ht').2.2.1
    have eq : base (l.map (bump s)) (u s) t = M := by
      unfold base M u
      rw [sum_bump, hi, ← one_smul ℂ (1 : Matrix V V ℂ)] 
      simp only [one_smul, smul_add, smul_smul]
      rw [← add_smul, ← add_smul]
      push_cast
      ring_nf
    rw [eq, List.length_map] at hi'
    exact hi'
  have h4 := le_of_tendsto_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (hf.tendsto 0))
    (tendsto_nhdsWithin_of_tendsto_nhds (hg.tendsto 0)) hh
  have b : (bump (V := V) 0) = id := by funext A; simp [bump]
  simpa [f, g, e, b, M] using h4

theorem beyond (l : List (Matrix V V ℂ)) {ε x : ℝ} (hε : 0 < ε)
    (hl : ∀ A ∈ l, A.PosSemidef) (hb : ∀ A ∈ l, A.trace.re ≤ ε) (hi : l.sum = 1)
    (hx : (1 + Real.sqrt ε)^2 < x) :
    0 < (mixed l ((x:ℂ) • (1 : Matrix V V ℂ))).re := by
  let a := Real.sqrt ε
  let t := 1 + a
  let c := a / t
  have ha : 0 < a := Real.sqrt_pos.mpr hε
  have ht : 0 < t := by unfold t; positivity
  have hc : 0 < c := div_pos ha ht
  have hs : c < 1 := (div_lt_one ht).mpr (by unfold t; linarith)
  have hd : 1 / t + c ≤ 1 := by unfold c; rw [← add_div, div_self ht.ne']
  have hu : 0 < x - t := by
    change (1 + a)^2 < x at hx
    unfold t
    nlinarith
  have he : ε < c * (x - t) := by
    have h : a^2 = ε := Real.sq_sqrt hε.le
    change t^2 < x at hx
    calc
      ε = c * (t^2 - t) := by
        rw [← h]
        unfold c
        field_simp
        unfold t
        ring
      _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub_right hx t) hc
  exact lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.mpr hs) _) (pow_pos hu _))
    (lower l hl hb hi ht hc hs hd hu he)

theorem root_cap (l : List (Matrix V V ℂ)) {ε : ℝ} (hε : 0 < ε)
    (hl : ∀ A ∈ l, A.PosSemidef) (ht : ∀ A ∈ l, A.trace.re ≤ ε) (hi : l.sum = 1)
    (z : ℂ) (hz : mixed l (z • (1 : Matrix V V ℂ)) = 0) :
    z.re ≤ (1 + Real.sqrt ε)^2 := by
  by_contra! h
  have him := mixed_real_roots l hl (A := 1) (M := 0) PosDef.one isHermitian_zero z
    (by simpa using hz)
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
  have hp := beyond l hε hl ht hi h
  rw [he, hz] at hp
  exact lt_irrefl _ hp

end InterlacingAndEntropy.Mixed
