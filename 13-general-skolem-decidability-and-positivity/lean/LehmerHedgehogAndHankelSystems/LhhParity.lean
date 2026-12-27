module
public import LehmerHedgehogAndHankelSystems.LhhRadical
public import LehmerHedgehogAndHankelSystems.LhhHankel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma normalized_degree {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P) :
    0 < P.natDegree := by
  by_contra! h
  have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [h0, C_1] at e
  exact hi.not_isUnit (e ▸ isUnit_one)

lemma prime_square_descent {P Y D W : ℤ[X]} (hi : Irreducible P) (hp : 0 < P.natDegree)
    (hd : D ≠ 0) (he : W^2 = D^2 * (P * Y)) : P ∣ Y := by
  have dw : P ∣ W := hi.prime.dvd_of_dvd_pow (n := 2) (by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right P Y) _)
  obtain ⟨A,rfl⟩ := dw
  have hx : P * A^2 = D^2 * Y := by
    apply mul_left_cancel₀ hi.ne_zero
    linear_combination he
  rcases hi.prime.dvd_or_dvd (show P ∣ D^2 * Y from ⟨_, hx.symm⟩) with h | h
  · obtain ⟨B, heq⟩ := hi.prime.dvd_of_dvd_pow h
    have hb : B ≠ 0 := right_ne_zero_of_mul (heq ▸ hd : P*B ≠ 0)
    have hlt : B.natDegree < D.natDegree := by
      rw [heq, natDegree_mul hi.ne_zero hb]
      omega
    apply prime_square_descent (D := B) (W := A) hi hp hb
    apply mul_left_cancel₀ hi.ne_zero
    rw [heq] at hx
    linear_combination hx
  · exact h
termination_by D.natDegree

lemma twist_equal {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hd : P ∣ P.comp (-X)) :
    P.comp (-X) = P := by
  obtain ⟨Q, e⟩ := hd
  have eq := congrArg (fun A : ℤ[X] => A.coeff 0) e
  simp [twist_coeff, h0] at eq
  have hp : P ≠ 0 := by intro h; simp [h] at h0
  have hq : Q ≠ 0 := by intro h; simp [h] at eq
  have deg := congrArg natDegree e
  rw [natDegree_comp, natDegree_neg, natDegree_X, natDegree_mul hp hq] at deg
  rw [e, eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)]
  simp [← eq]

lemma rational_forces_divisibility {P : ℤ[X]} (h0 : P.coeff 0 = 1)
    (hi : Irreducible P) (ht : P.comp (-X) ≠ P) {f : PowerSeries ℤ}
    (hf : IsDimitrovSeries P f) (hr : IsRational f) :
    P ∣ expand ℤ 2 (graeffe (graeffe P)) := by
  obtain ⟨D,W,hd,ew⟩ := hr
  have e : W^2 = D^2 * radicand P := by
    apply Polynomial.coe_inj.mp
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, ← ew, mul_pow, hf.2]
  have e' := congrArg (expand ℤ 2) e
  rw [_root_.map_pow, _root_.map_mul, _root_.map_pow, radicand, _root_.map_mul, graeffe_spec,
    mul_assoc P] at e'
  have hy := prime_square_descent hi (normalized_degree h0 hi)
    ((expand_ne_zero (by decide : 0 < 2)).mpr hd) e'
  exact (hi.prime.dvd_or_dvd hy).resolve_left (fun h => ht (twist_equal h0 h))

lemma graeffe_eval (P : ℤ[X]) (z : ℂ) :
    aeval (z^2) (graeffe P) = aeval z P * aeval (-z) P := by
  rw [← expand_aeval, graeffe_spec, _root_.map_mul, aeval_comp, _root_.map_neg, aeval_X]

lemma graeffe_preimage {P : ℤ[X]} {z : ℂ} (hz : aeval z (graeffe P) = 0) :
    ∃ w : ℂ, aeval w P = 0 ∧ w^2 = z := by
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  rw [graeffe_eval, mul_eq_zero] at hz
  exact hz.elim (fun h => ⟨w,h,rfl⟩) (fun h => ⟨-w,h,neg_sq _⟩)

def HasWanderingRoot (P : ℤ[X]) : Prop :=
  ∃ z : ℂ, aeval z P = 0 ∧ z ≠ 0 ∧ ∀ n : ℕ, 0 < n → z^n ≠ 1

lemma wandering_powers {z : ℂ} (hz : z ≠ 0) (hn : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    Function.Injective (fun n : ℕ => z^n) := by
  have hlt : ∀ m n : ℕ, m < n → z^m ≠ z^n := by
    intro m n h e
    apply hn (n-m) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero m hz)
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one, e]
  intro m n h
  exact le_antisymm (le_of_not_gt (fun e => hlt _ _ e h.symm))
    (le_of_not_gt (fun e => hlt _ _ e h))

theorem dimitrov_nonrational {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P)
    (ht : P.comp (-X) ≠ P) (hw : HasWanderingRoot P) {f : PowerSeries ℤ}
    (hf : IsDimitrovSeries P f) : ¬IsRational f := by
  classical
  intro hr
  have hd := rational_forces_divisibility h0 hi ht hf hr
  let S := ((graeffe P).aroots ℂ).toFinset
  have hnz : graeffe P ≠ 0 := by
    intro h
    have h' := graeffe_constant P
    simp [h, h0] at h'
  have mem : ∀ z : ℂ, z ∈ S ↔ aeval z (graeffe P) = 0 := by
    intro z
    simp only [S, Multiset.mem_toFinset, mem_aroots, hnz, ne_eq, not_false_eq_true, true_and]
  have se : S = S.image (fun w => w^2) := by
    apply Finset.eq_of_subset_of_card_le _ Finset.card_image_le
    intro z hz
    obtain ⟨w,hw',rfl⟩ := graeffe_preimage ((mem z).mp hz)
    have e := aeval_eq_zero_of_dvd_aeval_eq_zero hd hw'
    rw [expand_aeval] at e
    obtain ⟨v,hv,hvw⟩ := graeffe_preimage e
    exact Finset.mem_image.mpr ⟨v, (mem v).mpr hv, hvw⟩
  obtain ⟨z,hz,hne,hn⟩ := hw
  have hall : ∀ n : ℕ, (z^2)^(2^n : ℕ) ∈ S := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_one, mem, graeffe_eval, hz, zero_mul]
    | succ n ih =>
      rw [pow_succ (2 : ℕ) n, pow_mul, se]
      exact Finset.mem_image_of_mem _ ih
  obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨_,hall n⟩ : S))
  have he : (z^2)^(2^i : ℕ) = (z^2)^(2^j : ℕ) := congrArg Subtype.val e
  rw [← pow_mul, ← pow_mul] at he
  exact hij ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (wandering_powers hne hn he)))

theorem dimitrov_hankel {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P)
    (ht : P.comp (-X) ≠ P) (hw : HasWanderingRoot P) {f : PowerSeries ℤ}
    (hf : IsDimitrovSeries P f) (r : ℕ) : ∃ N ≥ r, 1 ≤ |(hankel N f).det| := by
  obtain ⟨N,hN,hd⟩ := hankel_nonzero_often (dimitrov_nonrational h0 hi ht hw hf) r
  exact ⟨N,hN,hankel_int_lower hd⟩

#print axioms normalized_degree
#print axioms prime_square_descent
#print axioms twist_equal
#print axioms rational_forces_divisibility
#print axioms graeffe_eval
#print axioms graeffe_preimage
#print axioms wandering_powers
#print axioms dimitrov_nonrational
#print axioms dimitrov_hankel

end LehmerHedgehogAndHankelSystems

