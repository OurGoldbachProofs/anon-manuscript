import CondensedCrown.JointContract

/-! The success probability for a rectangular projection. -/

noncomputable section
namespace CondensedCrown.Joint
open CondensedApex.Projection Finset Module
open scoped Classical

abbrev Coord (q k : ℕ) := Fin k → ZMod q

def prob (q k u : ℕ) [Fact q.Prime] : ℝ :=
  (Nat.card {A : Coord q k →ₗ[ZMod q] Coord q u // Function.Injective A} : ℝ) /
    (q:ℝ)^(k*u)

variable {q k u : ℕ} [Fact q.Prime]

lemma coord_dim (q k : ℕ) [Fact q.Prime] : finrank (ZMod q) (Coord q k) = k := by
  rw [finrank_pi, Fintype.card_fin]

lemma prob_sum [Fintype (Coord q k →ₗ[ZMod q] Coord q u)] :
    prob q k u = (∑ A : Coord q k →ₗ[ZMod q] Coord q u, full A) /
      Fintype.card (Coord q k →ₗ[ZMod q] Coord q u) := by
  rw [prob, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Module.card_eq_pow_finrank (K := ZMod q) (V := Coord q k →ₗ[ZMod q] Coord q u),
    ZMod.card, finrank_linearMap, coord_dim, coord_dim, Nat.cast_pow]
  congr 1
  have h := sum_filter (s := univ)
    (fun A : Coord q k →ₗ[ZMod q] Coord q u => Function.Injective A) (fun _ => (1:ℝ))
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (sum_congr rfl fun A _ => ?_)
  by_cases ha : Function.Injective A <;> simp [full, ha]

lemma prob_bounds (q k u : ℕ) [Fact q.Prime] : 0 ≤ prob q k u ∧ prob q k u ≤ 1 := by
  let _ := CondensedDeep.Grass.hom_finite (q := q) (Coord q k) (Coord q u)
  let _ := Fintype.ofFinite (Coord q k →ₗ[ZMod q] Coord q u)
  rw [prob_sum]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (full_bounds _).1) (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity), one_mul]
  exact (sum_le_sum (s := univ) (fun A _ =>
    (full_bounds (A : Coord q k →ₗ[ZMod q] Coord q u)).2)).trans_eq (by simp)

lemma prob_ge (hq : 3 ≤ q) (hk : k ≤ u) : 1/2 ≤ prob q k u := by
  have hc := CondensedDeep.Grass.rank_injective_count hq (coord_dim q k) (coord_dim q u) hk
  have h : (q:ℝ)^(k*u) ≤
      (Nat.card {A : Coord q k →ₗ[ZMod q] Coord q u // Function.Injective A}:ℝ)*2 := by
    exact_mod_cast hc
  rw [prob, le_div_iff₀ (by positivity)]
  linarith only [h]

lemma full_zero {V : Type} [AddCommGroup V] [Fintype V] [Module (ZMod q) V]
    (A : V →ₗ[ZMod q] Coord q u) (hu : u < finrank (ZMod q) V) : full A = 0 := by
  unfold full
  apply ite_eq_right
  intro hi
  exact hu.not_ge ((LinearMap.finrank_le_finrank_of_injective hi).trans_eq (coord_dim q u))

lemma prob_zero (q : ℕ) [Fact q.Prime] (hu : u < k) : prob q k u = 0 := by
  let _ := CondensedDeep.Grass.hom_finite (q := q) (Coord q k) (Coord q u)
  let _ := Fintype.ofFinite (Coord q k →ₗ[ZMod q] Coord q u)
  rw [prob_sum]
  simp only [fun A : Coord q k →ₗ[ZMod q] Coord q u =>
    full_zero A ((coord_dim q k).symm ▸ hu : u < finrank (ZMod q) (Coord q k)),
    sum_const_zero, zero_div]

variable {Y : Type} [AddCommGroup Y] [Module (ZMod q) Y]

theorem rectangular_mean [Fintype (Y →ₗ[ZMod q] Coord q u)]
    (A : Coord q k →ₗ[ZMod q] Y) :
    ∑ P : Y →ₗ[ZMod q] Coord q u, full (P.comp A) =
      Fintype.card (Y →ₗ[ZMod q] Coord q u) * (prob q k u * full A) := by
  let _ := CondensedDeep.Grass.hom_finite (q := q) (Coord q k) (Coord q u)
  let _ := Fintype.ofFinite (Coord q k →ₗ[ZMod q] Coord q u)
  by_cases h : Function.Injective A
  · obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective A (LinearMap.ker_eq_bot.mpr h)
    have translate (C : Coord q k →ₗ[ZMod q] Coord q u) :
        ∑ P : Y →ₗ[ZMod q] Coord q u, full (P.comp A + C) =
          ∑ P : Y →ₗ[ZMod q] Coord q u, full (P.comp A) := by
      have shift (P : Y →ₗ[ZMod q] Coord q u) :
          (P + C.comp L).comp A = P.comp A + C := by
        rw [LinearMap.add_comp, LinearMap.comp_assoc, hL, LinearMap.comp_id]
      conv_lhs => simp only [← shift]
      exact Equiv.sum_comp (Equiv.addRight (C.comp L)) (fun P => full (P.comp A))
    have orbit (P : Y →ₗ[ZMod q] Coord q u) :
        ∑ C : Coord q k →ₗ[ZMod q] Coord q u, full (P.comp A + C) =
          ∑ C : Coord q k →ₗ[ZMod q] Coord q u, full C :=
      Equiv.sum_comp (Equiv.addLeft (P.comp A)) full
    rw [show full A = 1 by simp [full,h], mul_one, prob_sum, ← mul_div_assoc]
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    conv_lhs => enter [2,C]; rw [← translate C]
    rw [sum_comm]
    simp only [orbit, sum_const, card_univ, nsmul_eq_mul]
  have hh (P : Y →ₗ[ZMod q] Coord q u) : ¬ Function.Injective (P.comp A) :=
    fun hinj => h (fun _ _ he => hinj (congrArg P he))
  simp only [full, h, hh, ↓reduceIte, sum_const_zero, mul_zero]

end CondensedCrown.Joint
