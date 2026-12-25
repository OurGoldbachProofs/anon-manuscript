import AffineShiftedStrip.ComparisonProjection

/-! Within a fixed coarse record, the remaining information consists of
a quotient residue modulo f and L leading coefficients. This works without
coprimality of f and H. -/
namespace AffineShiftedStrip.Comparison
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {K : Type*} [Field K] {H f : K[X]} {L : ℕ}

def tag (H : K[X]) (m : ℕ) (u : K[X]) := (AdjoinRoot.mk H u, fun n : ℕ => u.coeff (m+n))

theorem tag_eq (H : K[X]) (m : ℕ) (u v : K[X]) :
    tag H m u = tag H m v ↔ H ∣ u-v ∧ (u-v).degree < m := by
  rw [tag,tag,Prod.mk.injEq,AdjoinRoot.mk_eq_mk,degree_lt_iff_coeff_zero]
  refine and_congr_right fun _ => ⟨fun e n hn => ?_,fun e => ?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [coeff_sub,sub_eq_zero]
    exact congrFun e k
  funext n
  simpa only [coeff_sub,sub_eq_zero] using e (m+n) (Nat.le_add_right _ _)

def digits (H f : K[X]) (m L : ℕ) (v u : K[X]) : (Fin L → K) × (Fin L → K) :=
  (fun i => ((u-v) /ₘ H %ₘ f).coeff i.val, fun i => u.coeff (m+i.val))

theorem refine_tag (hh : H.Monic) (hf : f.Monic) (hl : f.natDegree ≤ L)
    (m : ℕ) {u v w : K[X]}
    (hu : tag H (m+L) u = tag H (m+L) w) (hv : tag H (m+L) v = tag H (m+L) w)
    (hd : digits H f m L w u = digits H f m L w v) :
    tag (H*f) m u = tag (H*f) m v := by
  have he := (tag_eq _ _ _ _).mp (hu.trans hv.symm)
  have hm (x : K[X]) : H * ((x-w) /ₘ H) = x-w ↔ H ∣ x-w := by
    constructor
    · exact fun e => ⟨_,e.symm⟩
    intro h
    simpa only [(modByMonic_eq_zero_iff_dvd hh).mpr h,zero_add] using modByMonic_add_div (x-w) H
  have e : f ∣ (u-w) /ₘ H - (v-w) /ₘ H := by
    rw [← modByMonic_eq_zero_iff_dvd hf,sub_modByMonic,sub_eq_zero]
    ext i
    by_cases hi : i < L
    · exact congrFun (congrArg Prod.fst hd) ⟨i,hi⟩
    have hv' (p : K[X]) : (p %ₘ f).coeff i = 0 := by
      apply coeff_eq_zero_of_degree_lt
      apply (degree_modByMonic_lt _ hf).trans_le
      rw [degree_eq_natDegree hf.ne_zero]
      exact Nat.cast_le.mpr (hl.trans (not_lt.mp hi))
    rw [hv',hv']
  rw [tag_eq]
  constructor
  · have h : H * f ∣ H * ((u-w) /ₘ H - (v-w) /ₘ H) := mul_dvd_mul_left H e
    rw [mul_sub,(hm u).mpr ((tag_eq _ _ _ _).mp hu).1,
      (hm v).mpr ((tag_eq _ _ _ _).mp hv).1,sub_sub_sub_cancel_right] at h
    exact h
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  by_cases hb : m+L ≤ i
  · exact (degree_lt_iff_coeff_zero _ _).mp he.2 i hb
  rw [coeff_sub,sub_eq_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact congrFun (congrArg Prod.snd hd) ⟨k,by omega⟩

variable [Fintype K]

theorem record_mass {T : Type*} [Fintype T] {m : ℕ}
    (hh : H.Monic) (hf : f.Monic) (hl : f.natDegree ≤ L)
    (u : T → K[X]) (separate : Function.Injective (fun x => tag (H*f) m (u x)))
    (k : T → ℂ) (w : K[X]) (support : ∀ x, k x ≠ 0 → tag H (m+L) (u x) = tag H (m+L) w)
    (unit : ∀ x, ‖k x‖ ≤ 1) :
    ∑ x, ‖k x‖ ≤ (Fintype.card K:ℝ)^(2*L) :=
  digit_bound k (fun x => digits H f m L w (u x))
    (fun x y hx hy e => separate (refine_tag hh hf hl m (support x hx) (support y hy) e)) unit

variable {ι N D : Type*} {G M : ι → Type*} [Fintype ι] [Fintype N] [Fintype D]
  [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)] [∀ i, Fintype (M i)]

theorem polynomial_projection {t : ℕ} (hh : H.Monic) (hf : f.Monic) (hl : f.natDegree ≤ L)
    (r : Sigma G → K[X]) (sep : Function.Injective (fun x => tag (H*f) t (r x)))
    (m : ∀ i, M i → G i) (n : ∀ i, N → G i) (b : ∀ i, D → G i)
    (a : ∀ i, M i → ℂ) (g : N → ℂ) (p : D → ℂ) (A : Matrix (Sigma G) (Sigma G) ℂ)
    {Y V : ℝ} (hY : 0 ≤ Y)
    (support : ∀ x y, A x y ≠ 0 → tag H (t+L) (r x) = tag H (t+L) (r y))
    (unit : ∀ x y, ‖A x y‖ ≤ 1) :
    let u : Sigma G → ℂ := fun x => packet (m x.1) (n x.1) (b x.1) (a x.1) g p x.2
    ‖star u ⬝ᵥ (A *ᵥ u)‖ / (Y * V^2) ≤
      (Fintype.card K:ℝ)^(2*L) / (Y * V^2) *
      ∑ i, (Fintype.card (G i) : ℝ)⁻¹ * ∑ χ : AddChar (G i) ℂ,
        ‖moment (m i) (a i) χ * moment (n i) g χ‖^2 * ‖moment (b i) p χ‖^2 :=
  frequency_projection m n b a g p A hY
    (fun x => record_mass hh hf hl r sep (A x) (r x) (fun y h => (support x y h).symm) (unit x))
    (fun y => record_mass hh hf hl r sep (fun x => A x y) (r y)
      (fun x h => support x y h) (fun x => unit x y))

end
end AffineShiftedStrip.Comparison
