import CondensedCrown.JointMean

/-! Simultaneous concentration for all source dimensions up to a given bound. -/

noncomputable section
namespace CondensedCrown.Joint
open CondensedApex.Projection Finset Module
open scoped Classical

variable {q b K : ℕ} [Fact q.Prime]
    {Y : Type} [AddCommGroup Y] [Module (ZMod q) Y]

lemma source_change {V W : Type} [AddCommGroup V] [AddCommGroup W] [Fintype W]
    [Module (ZMod q) V] [Module (ZMod q) W] {k : ℕ}
    (e : Coord q k ≃ₗ[ZMod q] W) (A : W →ₗ[ZMod q] V) :
    full (A.comp e.toLinearMap) = full A := by
  have he : Function.Injective (A.comp e.toLinearMap) ↔ Function.Injective A := by
    constructor
    · intro h x y hxy
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      exact congrArg e (h (show (A.comp e.toLinearMap) u = (A.comp e.toLinearMap) v from hxy))
    exact fun h => h.comp e.injective
  simp only [full, he]

variable [Fintype Y]

lemma test_count (l : ℕ) (hb : finrank (ZMod q) Y = b) (hq : 3 ≤ q)
    [∀ k : ℕ, Fintype (Coord q k →ₗ[ZMod q] Y)] :
    Fintype.card (Σ k : Fin (l+1), Coord q k.val →ₗ[ZMod q] Y) ≤ q^(l*b+l+1) := by
  have hi (k : Fin (l+1)) : Fintype.card (Coord q k.val →ₗ[ZMod q] Y) ≤ q^(l*b) := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card,
      finrank_linearMap, coord_dim, hb]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right b (Nat.le_of_lt_succ k.isLt))
  rw [Fintype.card_sigma]
  apply le_trans (sum_le_sum (fun k _ => hi k))
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Nat.add_assoc, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (show 2 ≤ q by omega) _)).le

theorem simultaneous (l u : ℕ) (hq : 3 ≤ q) (hb : finrank (ZMod q) Y = b) (hK : 0 < K) :
    ∃ P : Fin (K^2) → Y →ₗ[ZMod q] Coord q u,
      ∀ {V : Type} [AddCommGroup V] [Fintype V] [Module (ZMod q) V]
        (A : V →ₗ[ZMod q] Y), finrank (ZMod q) V ≤ l →
        |prob q (finrank (ZMod q) V) u * full A -
          ((K:ℝ)^2)⁻¹ * ∑ j, full ((P j).comp A)| ≤ ((↑(l*b+l+1:ℕ):ℝ)*q+2)/K := by
  let _ (k : ℕ) := CondensedDeep.Grass.hom_finite (q := q) (Coord q k) Y
  let _ (k : ℕ) := Fintype.ofFinite (Coord q k →ₗ[ZMod q] Y)
  let _ := CondensedDeep.Grass.hom_finite (q := q) Y (Coord q u)
  let _ := Fintype.ofFinite (Y →ₗ[ZMod q] Coord q u)
  let I := Σ k : Fin (l+1), Coord q k.val →ₗ[ZMod q] Y
  let f (i : I) (P : Y →ₗ[ZMod q] Coord q u) :=
    full (P.comp i.2) - prob q i.1.val u * full i.2
  have hf (i : I) (P) : |f i P| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := prob_bounds q i.1.val u
    have hm : prob q i.1.val u * full i.2 ≤ 1*1 :=
      mul_le_mul h₂ (full_bounds i.2).2 (full_bounds i.2).1 zero_le_one
    have hn := mul_nonneg h₁ (full_bounds i.2).1
    exact abs_le.mpr ⟨by unfold f; linarith only [(full_bounds (P.comp i.2)).1,hm],
      by unfold f; linarith only [(full_bounds (P.comp i.2)).2,hn]⟩
  have hz (i : I) : ∑ P, f i P = 0 := by
    unfold f
    rw [sum_sub_distrib, rectangular_mean, sum_const, card_univ, nsmul_eq_mul, sub_self]
  have hc : (Fintype.card I : ℝ) ≤ (q:ℝ)^(l*b+l+1) := by
    exact_mod_cast test_count l hb hq
  have hd : 2 * (Fintype.card I:ℝ) * Real.exp 1 ≤ Real.exp ((↑(l*b+l+1:ℕ):ℝ)*q+2) := by
    apply le_trans _ (number_bound (show 1 ≤ (q:ℝ) by exact_mod_cast (show 1 ≤ q by omega)) _)
    gcongr
  obtain ⟨P,hP⟩ := sample hK f hf hz hd
  refine ⟨P,?_⟩
  intro V _ _ _ A hA
  let k : Fin (l+1) := ⟨finrank (ZMod q) V, Nat.lt_succ_of_le hA⟩
  let e := LinearEquiv.ofFinrankEq (Coord q k.val) V (coord_dim q k.val)
  have hs := hP ⟨k,A.comp e.toLinearMap⟩
  apply rescale (by positivity : (0:ℝ) < K)
  simpa only [f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    Nat.cast_pow,← LinearMap.comp_assoc,source_change] using hs

end CondensedCrown.Joint
