/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucConvex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace FranklUnionClosedEntropy

def G_SCALE : ℕ := 1000000
def M_SCALE : ℕ := 100000000
def P_SCALE : ℕ := 100000000
def M2_SCALE : ℕ := M_SCALE * M_SCALE
def M8_SCALE : ℕ := M2_SCALE * M2_SCALE * M2_SCALE * M2_SCALE
def GU_MILLI : ℕ := G_SCALE * UNIT / 1000

abbrev Vec4 := ℕ × ℕ × ℕ × ℕ
abbrev Vec6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def vec4Get (v : Vec4) (s : Fin 4) : ℕ :=
  match s.val with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

def vec4Flip (v : Vec4) : Vec4 := (v.1, v.2.2.1, v.2.1, v.2.2.2)

noncomputable def vec4ToReal (v : Vec4) (s : Fin 4) : ℝ :=
  (vec4Get v s : ℝ) / (M_SCALE : ℝ)

lemma vec4ToReal_flip (v : Vec4) (s : Fin 4) :
    vec4ToReal (vec4Flip v) s = swapMid (vec4ToReal v) s := by
  fin_cases s <;> rfl

def vec6ToFin (r : Vec6) (c : Fin 6) : ℕ :=
  match c.val with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | 3 => r.2.2.2.1
  | 4 => r.2.2.2.2.1
  | _ => r.2.2.2.2.2

def checkRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => checkRange P d lo && checkRange P d (lo + 2 ^ d)

lemma checkRange_spec (P : ℕ → Bool) :
    ∀ d lo i, lo ≤ i → i < lo + 2 ^ d → checkRange P d lo = true → P i = true
  | 0, lo, i, hlo, hhi, h => by
      have : i = lo := by omega
      subst this; exact h
  | d + 1, lo, i, hlo, hhi, h => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ d
      · exact checkRange_spec P d lo i hlo hmid h.1
      · have hhi' : i < (lo + 2 ^ d) + 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        exact checkRange_spec P d (lo + 2 ^ d) i (by omega) hhi' h.2

structure BandData where
  loNum : ℕ
  hiNum : ℕ
  K : ℕ
  V : ℕ
  node : ℕ → ℕ
  tmid : ℕ → ℕ
  eLo : ℕ → ℤ
  eHi : ℕ → ℤ
  err : ℕ → ℤ
  priceA : ℕ → ℕ
  priceF : ℕ → ℕ
  priceG : ℕ → ℕ
  vert : ℕ → Vec4
  mix : ℕ → ℕ → List (ℕ × ℕ)

def BandData.vertBoth (B : BandData) (idx : ℕ) : Vec4 :=
  if idx < B.V then B.vert idx else vec4Flip (B.vert (idx - B.V))

def checkVPair (v1 v2 : Vec4) (wit : Option Vec6) : Bool :=
  let (p, a, b, c) := v1
  let (q, r, u, v) := v2
  let w0 := p * q
  let w1 := a * r
  let w2 := a * u
  let w3 := b * r
  let w4 := b * u
  let w5 := c * (r + u + v) + (a + b) * v
  match wit with
  | none =>
      let tail := w1 + w2 + w3 + w4 + w5
      decide (w0 * w0 * w0 * w0 + tail * tail * tail * tail ≤ M8_SCALE)
  | some (r0, r1, r2, r3, r4, r5) =>
      let n := r0 + r1 + r2 + r3 + r4 + r5
      let sa := r0 + r1
      let sb := r0 + r2
      let sc := r0 + r3
      let sd := r0 + r4
      let se := n - sa
      let sf := n - sb
      let sg := n - sc
      let sh := n - sd
      decide (0 < r0 ∧ 0 < r1 ∧ 0 < r2 ∧ 0 < r3 ∧ 0 < r4 ∧ 0 < r5 ∧
        w0 * w0 * w0 * w0 * (sa * sb * sc * sd) ≤ M8_SCALE * (r0 * r0 * r0 * r0) ∧
        w1 * w1 * w1 * w1 * (sa * sf * sg * sh) ≤ M8_SCALE * (r1 * r1 * r1 * r1) ∧
        w2 * w2 * w2 * w2 * (se * sb * sg * sh) ≤ M8_SCALE * (r2 * r2 * r2 * r2) ∧
        w3 * w3 * w3 * w3 * (se * sf * sc * sh) ≤ M8_SCALE * (r3 * r3 * r3 * r3) ∧
        w4 * w4 * w4 * w4 * (se * sf * sg * sd) ≤ M8_SCALE * (r4 * r4 * r4 * r4) ∧
        w5 * w5 * w5 * w5 * (se * sf * sg * sh) ≤ M8_SCALE * (r5 * r5 * r5 * r5))

lemma checkVPair_sound {v1 v2 : Vec4} {wit : Option Vec6}
    (hv1 : 0 < v1.1 ∧ 0 < v1.2.1 ∧ 0 < v1.2.2.1 ∧ 0 < v1.2.2.2)
    (hv2 : 0 < v2.1 ∧ 0 < v2.2.1 ∧ 0 < v2.2.2.1 ∧ 0 < v2.2.2.2)
    (hcheck : checkVPair v1 v2 wit = true) :
    PredBound (vec4ToReal v1) (vec4ToReal v2) := by
  have ht : ∀ s : Fin 4, 0 < vec4ToReal v1 s := by
    intro s
    have hM : (0 : ℝ) < (M_SCALE : ℝ) := by norm_num [M_SCALE]
    fin_cases s <;> (unfold vec4ToReal vec4Get; dsimp; exact div_pos (by exact_mod_cast (by tauto : 0 < _)) hM)
  have hv : ∀ s : Fin 4, 0 < vec4ToReal v2 s := by
    intro s
    have hM : (0 : ℝ) < (M_SCALE : ℝ) := by norm_num [M_SCALE]
    fin_cases s <;> (unfold vec4ToReal vec4Get; dsimp; exact div_pos (by exact_mod_cast (by tauto : 0 < _)) hM)
  rcases v1 with ⟨p, a, b, c⟩
  rcases v2 with ⟨q, r, u, v⟩
  have hM2_pos : (0 : ℝ) < (M_SCALE : ℝ) ^ 2 := by norm_num [M_SCALE]
  have hM8_eq : (M8_SCALE : ℝ) = ((M_SCALE : ℝ) ^ 2) ^ 4 := by
    norm_num [M8_SCALE, M2_SCALE, M_SCALE]
  have hB :
      B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 0 = ((p * q : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 ∧
      B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 1 = ((a * r : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 ∧
      B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 2 = ((a * u : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 ∧
      B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 3 = ((b * r : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 ∧
      B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 4 = ((b * u : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 ∧
      B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 5 =
        ((c * (r + u + v) + (a + b) * v : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [B_cell, vec4ToReal, vec4Get]
      ring
  cases wit with
  | none =>
      apply shortcut_imp_PredBound ht hv
      simp only [checkVPair, decide_eq_true_eq] at hcheck
      have hcast : ((p * q : ℕ) : ℝ) ^ 4 +
          (((a * r + a * u + b * r + b * u + (c * (r + u + v) + (a + b) * v) : ℕ) : ℝ)) ^ 4 ≤
          (M8_SCALE : ℝ) := by
        have hnat : (p * q) ^ 4 + (a * r + a * u + b * r + b * u + (c * (r + u + v) + (a + b) * v)) ^ 4 ≤ M8_SCALE := by
          convert hcheck using 1; ring
        exact_mod_cast hnat
      rw [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2]
      have hsum_tail :
          ((a * r : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 + ((a * u : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 +
          ((b * r : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 + ((b * u : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 +
          ((c * (r + u + v) + (a + b) * v : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 =
          ((a * r + a * u + b * r + b * u + (c * (r + u + v) + (a + b) * v) : ℕ) : ℝ) / (M_SCALE : ℝ) ^ 2 := by
        push_cast; ring
      rw [hsum_tail, div_pow, div_pow, ← add_div, div_le_one (pow_pos hM2_pos 4), ← hM8_eq]
      exact hcast
  | some R =>
      rcases R with ⟨r0, r1, r2, r3, r4, r5⟩
      simp only [checkVPair, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hc0, hc1, hc2, hc3, hc4, hc5⟩
      apply sixcell_witness_imp_PredBound ht hv (vec6ToFin (r0, r1, r2, r3, r4, r5))
      · intro idx; fin_cases idx <;> simp [vec6ToFin] <;> assumption
      · intro idx
        have hstep : ∀ (w Nval rval : ℕ),
            w * w * w * w * Nval ≤ M8_SCALE * (rval * rval * rval * rval) →
            ((w : ℝ) / (M_SCALE : ℝ) ^ 2) ^ 4 * (Nval : ℝ) ≤ (rval : ℝ) ^ 4 := by
          intro w Nval rval hle
          have hnat : w ^ 4 * Nval ≤ M8_SCALE * rval ^ 4 := by
            convert hle using 1 <;> ring
          have hR : (w : ℝ) ^ 4 * (Nval : ℝ) ≤ (M8_SCALE : ℝ) * (rval : ℝ) ^ 4 := by
            exact_mod_cast hnat
          rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hM2_pos 4), ← hM8_eq]
          linarith
        fin_cases idx
        · change B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 0 ^ 4 *
              (N_cell (vec6ToFin (r0, r1, r2, r3, r4, r5)) 0 : ℝ) ≤ (vec6ToFin (r0, r1, r2, r3, r4, r5) 0 : ℝ) ^ 4
          rw [hB.1]; exact hstep _ _ _ hc0
        · change B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 1 ^ 4 *
              (N_cell (vec6ToFin (r0, r1, r2, r3, r4, r5)) 1 : ℝ) ≤ (vec6ToFin (r0, r1, r2, r3, r4, r5) 1 : ℝ) ^ 4
          rw [hB.2.1]; exact hstep _ _ _ hc1
        · change B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 2 ^ 4 *
              (N_cell (vec6ToFin (r0, r1, r2, r3, r4, r5)) 2 : ℝ) ≤ (vec6ToFin (r0, r1, r2, r3, r4, r5) 2 : ℝ) ^ 4
          rw [hB.2.2.1]; exact hstep _ _ _ hc2
        · change B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 3 ^ 4 *
              (N_cell (vec6ToFin (r0, r1, r2, r3, r4, r5)) 3 : ℝ) ≤ (vec6ToFin (r0, r1, r2, r3, r4, r5) 3 : ℝ) ^ 4
          rw [hB.2.2.2.1]; exact hstep _ _ _ hc3
        · change B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 4 ^ 4 *
              (N_cell (vec6ToFin (r0, r1, r2, r3, r4, r5)) 4 : ℝ) ≤ (vec6ToFin (r0, r1, r2, r3, r4, r5) 4 : ℝ) ^ 4
          rw [hB.2.2.2.2.1]; exact hstep _ _ _ hc4
        · change B_cell (vec4ToReal (p, a, b, c)) (vec4ToReal (q, r, u, v)) 5 ^ 4 *
              (N_cell (vec6ToFin (r0, r1, r2, r3, r4, r5)) 5 : ℝ) ≤ (vec6ToFin (r0, r1, r2, r3, r4, r5) 5 : ℝ) ^ 4
          rw [hB.2.2.2.2.2]; exact hstep _ _ _ hc5

end FranklUnionClosedEntropy
