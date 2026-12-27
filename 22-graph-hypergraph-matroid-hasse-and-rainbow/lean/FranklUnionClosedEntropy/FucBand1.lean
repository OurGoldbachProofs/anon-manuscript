/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBandSound
import FranklUnionClosedEntropy.FucBand1VP0
import FranklUnionClosedEntropy.FucBand1VP1
import FranklUnionClosedEntropy.FucBand1NP0
import FranklUnionClosedEntropy.FucBand1NP1
import FranklUnionClosedEntropy.FucBand1NP2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace FranklUnionClosedEntropy.Band1

lemma hvpairs_chk : checkRange checkVRow 6 0 = true :=
  checkRange_succ (checkRange_succ (checkRange_succ (checkRange_succ (hv_L0) (hv_L1)) (checkRange_succ (hv_L2) (hv_L3))) (checkRange_succ (checkRange_succ (hv_L4) (hv_L5)) (checkRange_succ (hv_L6) (hv_L7)))) (checkRange_succ (checkRange_succ (checkRange_succ (hv_L8) (hv_L9)) (checkRange_succ (hv_L10) (hv_L11))) (checkRange_succ (checkRange_succ (hv_L12) (hv_L13)) (checkRange_succ (hv_L14) (hv_L15))))

lemma hnpairs_chk : checkRange checkNRow 6 0 = true :=
  checkRange_succ (checkRange_succ (checkRange_succ (checkRange_succ (checkRange_succ (hn_L0) (hn_L1)) (checkRange_succ (hn_L2) (hn_L3))) (checkRange_succ (checkRange_succ (hn_L4) (hn_L5)) (checkRange_succ (hn_L6) (hn_L7)))) (checkRange_succ (checkRange_succ (checkRange_succ (hn_L8) (hn_L9)) (checkRange_succ (hn_L10) (hn_L11))) (checkRange_succ (checkRange_succ (hn_L12) (hn_L13)) (checkRange_succ (hn_L14) (hn_L15))))) (checkRange_succ (checkRange_succ (checkRange_succ (checkRange_succ (hn_L16) (hn_L17)) (checkRange_succ (hn_L18) (hn_L19))) (checkRange_succ (checkRange_succ (hn_L20) (hn_L21)) (checkRange_succ (hn_L22) (hn_L23)))) (checkRange_succ (checkRange_succ (checkRange_succ (hn_L24) (hn_L25)) (checkRange_succ (hn_L26) (hn_L27))) (checkRange_succ (checkRange_succ (hn_L28) (hn_L29)) (checkRange_succ (hn_L30) (hn_L31)))))

theorem band1_bound {n : ℕ} (μ : FinDist (Word n)) (coord : Fin n)
    (hm : (6088 : ℝ) / 10000 ≤ (μ.map (fun x => x coord)).p false)
    (he_lo : (28 : ℝ) / 1000 ≤ e_site μ coord)
    (he_hi : e_site μ coord ≤ (65 : ℝ) / 1000) :
    (1 : ℝ) / 20000 * e_site μ coord ≤ S_site μ coord := by
  refine band_sound data (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ μ coord hm he_lo he_hi
  · intro k hk
    have h := checkRange_spec _ 6 0 k (Nat.zero_le _) (by dsimp [data] at hk; omega) hnodes_chk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    dsimp [data] at hk
    rcases h with hge | hok
    · omega
    · exact hok
  · intro j hj
    have h := checkRange_spec _ 6 0 j (Nat.zero_le _) (by dsimp [data] at hj; omega) hinter_chk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    dsimp [data] at hj
    rcases h with hge | hok
    · omega
    · exact hok
  · intro v hv
    have h := checkRange_spec _ 6 0 v (Nat.zero_le _) (by dsimp [data] at hv; omega) hverts_chk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    dsimp [data] at hv
    rcases h with hge | hok
    · omega
    · exact hok
  · intro j k hj hkj
    refine ⟨wit j k, ?_⟩
    have hrow := checkRange_spec checkVRow 6 0 j (Nat.zero_le _) (by dsimp [data] at hj; omega) hvpairs_chk
    dsimp [data] at hj
    simp only [checkVRow, show ¬ (59 ≤ j) by omega, ↓reduceIte] at hrow
    have h := checkRange_spec _ 6 0 k (Nat.zero_le _) (by omega) hrow
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hgt | hok
    · omega
    · exact hok
  · intro i j hij hj
    have hrow := checkRange_spec checkNRow 6 0 i (Nat.zero_le _) (by dsimp [data] at hj; omega) hnpairs_chk
    dsimp [data] at hj
    simp only [checkNRow, show ¬ (43 ≤ i) by omega, ↓reduceIte] at hrow
    have h := checkRange_spec _ 6 0 j (Nat.zero_le _) (by omega) hrow
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hbad | hok
    · omega
    · exact hok

end FranklUnionClosedEntropy.Band1
