import IntegerSumProductAdelicSystems.IspLayers
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

theorem decode_multiplier {q n g e u v c d : ℕ}
    (hq : 0 < q) (hu : q.Coprime u) (hd' : q ^ e ∣ d)
    (hd : q ^ n * u ≡ q ^ n * v [MOD q ^ (n+g)])
    (hp : q ^ n * u * c ≡ q ^ n * v * d [MOD q ^ (n+g+e)]) :
    c ≡ d [MOD q ^ (g+e)] := by
  rw [pow_add] at hd
  have huv := Nat.ModEq.mul_left_cancel' (Nat.pow_pos hq).ne' hd
  rw [Nat.add_assoc, pow_add q n, Nat.mul_assoc, Nat.mul_assoc _ v] at hp
  have hprod := Nat.ModEq.mul_left_cancel' (Nat.pow_pos hq).ne' hp
  have hud : u*d ≡ v*d [MOD q^(g+e)] := by
    obtain ⟨r,hr⟩ := hd'
    rw [hr, pow_add]
    simpa only [Nat.mul_assoc] using (huv.mul_right' (q^e)).mul_right r
  exact Nat.ModEq.cancel_left_of_coprime (hu.pow_left _) (hprod.trans hud.symm)

theorem recover_first_digits {q c a b n g L : ℕ} (hq : q.Prime) (hc : 0 < c)
    (he : level q c + g ≤ L) (h : a*c ≡ b*c [MOD q^(n+L)]) :
    a ≡ b [MOD q^(n+g)] := by
  have hm := h.of_dvd (pow_dvd_pow q (show n+g+level q c ≤ n+L by omega))
  rw [pow_add q (n+g)] at hm
  have hc' := reassemble q c
  have h' : (a * mantissa q c) * q^level q c ≡ (b * mantissa q c) * q^level q c
      [MOD q^(n+g) * q^level q c] := by
    rw [Nat.mul_assoc, Nat.mul_assoc b, Nat.mul_comm (mantissa q c), hc']
    exact hm
  rw [Nat.mul_comm a, Nat.mul_comm b] at h'
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_ordCompl hq hc.ne').pow_left _)
    (Nat.ModEq.mul_right_cancel' (Nat.pow_pos hq.pos).ne' h')

theorem rounded_gap (v w Δ : ℕ) (hΔ : 0 < Δ) (h : v + Δ ≤ w) :
    let t := (Δ + 2) / 3
    v + (2*t-1) ≤ t * (w / t) := by
  dsimp
  have ht : 0 < (Δ + 2) / 3 := by omega
  have h₁ := Nat.div_add_mod w ((Δ + 2) / 3)
  have h₂ := Nat.mod_lt w ht
  omega

theorem equal_labels {q c d e t : ℕ} (hq : q.Prime) (hc : 0 < c) 
    (hlevel : level q c < e + t) (ht : 0 < t)
    (he : c ≡ d [MOD q^(2*t-1+e)]) :
    ∃ u v, c = q ^ level q c * u ∧ d = q ^ level q c * v ∧
      ¬q ∣ u ∧ ¬q ∣ v ∧ u ≡ v [MOD q^t] := by
  have hm := he.of_dvd (pow_dvd_pow q (show level q c + t ≤ 2*t-1+e by omega))
  have hdc : q^level q c ∣ d := by
    have h₁ := hm.of_dvd (pow_dvd_pow q (Nat.le_add_right _ _))
    exact (h₁.dvd_iff (dvd_refl _)).mp ⟨_, (reassemble q c).symm⟩
  obtain ⟨v,hv⟩ := hdc
  have hm' : q^level q c * mantissa q c ≡ q^level q c * v [MOD q^level q c * q^t] := by
    rw [reassemble, ← hv, ← pow_add]
    exact hm
  have hu := Nat.ModEq.mul_left_cancel' (Nat.pow_pos hq.pos).ne' hm'
  have hn : ¬q ∣ mantissa q c := Nat.not_dvd_ordCompl hq hc.ne'
  have hi := hu.dvd_iff (dvd_pow_self q ht.ne')
  exact ⟨_, v, (reassemble q c).symm, hv, hn, fun h => hn (hi.mpr h), hu⟩

theorem resampling_square {ι : Type*} (S : Finset ι) (success size : ι → ℝ)
    (ht : ∀ i ∈ S, 0 < size i) :
    (∑ i ∈ S, success i)^2 ≤ (∑ i ∈ S, size i) * (∑ i ∈ S, success i ^ 2 / size i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (size i))
    (fun i => success i / Real.sqrt (size i))
  have he : ∀ i ∈ S, Real.sqrt (size i) * (success i / Real.sqrt (size i)) = success i :=
    fun i hi => mul_div_cancel₀ _ (Real.sqrt_pos.mpr (ht i hi)).ne'
  rw [Finset.sum_congr rfl he, Finset.sum_congr rfl
    (fun i hi => Real.sq_sqrt (ht i hi).le), Finset.sum_congr rfl
    (fun i hi => by rw [div_pow, Real.sq_sqrt (ht i hi).le] :
      ∀ i ∈ S, (success i / Real.sqrt (size i)) ^ 2 = success i ^ 2 / size i)] at h
  exact h

end IntegerSumProductAdelicSystems
