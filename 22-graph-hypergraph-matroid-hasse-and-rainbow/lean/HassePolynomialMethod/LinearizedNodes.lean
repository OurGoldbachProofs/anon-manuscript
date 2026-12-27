import HassePolynomialMethod.FrobeniusWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {K : Type*} [Field K] {S : Finset K}

theorem simple_slope {a : K} (ha : a ∈ S) : (derivative (nodePoly S)).eval a ≠ 0 := by
  classical
  have e : nodePoly S = (X-C a) * nodePoly (S.erase a) :=
    (mul_prod_erase S (fun b => X-C b) ha).symm
  rw [e,derivative_mul]
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,sub_self,zero_mul,add_zero,
    derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]
  rw [nodePoly,eval_prod]
  exact prod_ne_zero_iff.mpr fun b hb => by
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (mem_erase.mp hb).1.symm

theorem translate_nodes (add : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)
    (sub : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S) (a : K) (ha : a ∈ S) :
    taylor a (nodePoly S) = nodePoly S := by
  change taylorAlgHom a (∏ b ∈ S, (X - C b)) = _
  rw [map_prod,nodePoly]
  apply prod_bij (fun b _ => b-a) (fun b hb => sub b hb a ha)
  · exact fun _ _ _ _ h => sub_left_inj.mp h
  · exact fun b hb => ⟨b+a,add b hb a ha,add_sub_cancel_right b a⟩
  · intro b _
    change taylor a (X - C b) = X - C (b - a)
    rw [map_sub,taylor_X,taylor_C,map_sub]
    ring

theorem constant_hasse (h0 : 0 ∈ S) (add : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)
    (sub : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S) {j : ℕ} (hj : 0 < j) :
    hasseDeriv j (nodePoly S) = C ((nodePoly S).coeff j) := by
  apply sub_eq_zero.mp
  by_contra hne
  have dv : nodePoly S ∣ hasseDeriv j (nodePoly S) - C ((nodePoly S).coeff j) := by
    apply (node_test (apart_field S) _).mpr
    intro a ha
    rw [eval_sub,eval_C,← taylor_coeff,translate_nodes add sub a ha,sub_self]
  have he := (natDegree_le_of_dvd dv hne).trans (natDegree_sub_le _ _)
  rw [natDegree_C,max_eq_left (Nat.zero_le _)] at he
  have hb := he.trans (natDegree_hasseDeriv_le _ _)
  rw [node_degree] at hb
  have := card_pos.mpr (show S.Nonempty from ⟨0,h0⟩)
  omega

theorem additive_slope (h0 : 0 ∈ S) (add : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)
    (sub : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S) :
    ∃ c : K, c ≠ 0 ∧ derivative (nodePoly S) = C c := by
  have h := constant_hasse h0 add sub (show 0 < 1 by decide)
  rw [hasseDeriv_one'] at h
  refine ⟨_,?_,h⟩
  have hn := simple_slope h0
  rwa [h,eval_C] at hn

theorem until_prime {p m : ℕ} [CharP K p] (hm : m ≤ p) (g : K[X])
    (h : derivative g = -1) : Straight g m := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub,germ_coeff,coeff_sub]
  rcases j with _ | j
  · simp
  rw [coeff_C_of_ne_zero (by omega)]
  by_cases hj0 : j = 0
  · simp [hj0,h]
  have he := LinearMap.congr_fun (hasseDeriv_comp (R := K) j 1) g
  change hasseDeriv j (hasseDeriv 1 g) = (j+1).choose j • hasseDeriv (j+1) g at he
  simp only [hasseDeriv_one',h,map_neg,
    hasseDeriv_apply_one j (by omega),neg_zero,Nat.choose_succ_self_right,
    nsmul_eq_mul] at he
  have hn : ((j+1 : ℕ) : K[X]) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K[X] p _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have he' := (mul_eq_zero.mp he.symm).resolve_left hn
  simp [he',coeff_X,hj0]

theorem scaled_window {k : ℕ} {u : K} (hu : u ≠ 0)
    (h : Straight (C u * nodePoly S) (k+1)) (P : K[X]) (hd : P.natDegree < S.card + k) :
    J (k+1) (C u * nodePoly S) P = 0 ↔ ∀ a ∈ S, P.eval a = 0 := by
  have ht := node_test (apart_field S)
  constructor
  · intro z a ha
    have he : (C u * nodePoly S).eval a = 0 := by
      rw [eval_mul,(ht _).mp dvd_rfl a ha,mul_zero]
    rw [← J_value k _ P he,z,eval_zero]
  · intro z
    obtain ⟨Q,hQ⟩ := (ht P).mpr z
    let G := C u * nodePoly S
    let W := C u⁻¹ * Q
    have eq : P = G * W := by
      unfold G W
      rw [mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hu,map_one,one_mul,hQ]
    by_cases hp : P = 0
    · simp [hp,J]
    rw [eq] at hp hd ⊢
    obtain ⟨hg,hw⟩ := mul_ne_zero_iff.mp hp
    rw [natDegree_mul hg hw,show G.natDegree = S.card from
      (natDegree_C_mul hu).trans (node_degree S)] at hd
    rw [telescope h,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega),mul_zero]

theorem additive_window {p k : ℕ} [CharP K p] (hk : k < p)
    (h0 : 0 ∈ S) (add : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)
    (sub : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S) :
    ∃ g : K[X], derivative g = -1 ∧
      (∀ P : K[X], P.natDegree < S.card + k →
        (J (k+1) g P = 0 ↔ ∀ a ∈ S, P.eval a = 0)) ∧
      J (k+1) g (g * X ^ k) = g ^ (k+1) := by
  obtain ⟨c,hc,h⟩ := additive_slope h0 add sub
  let g := C (-c⁻¹) * nodePoly S
  have he : derivative g = -1 := by
    unfold g
    rw [derivative_mul,derivative_C,zero_mul,zero_add,h,
      ← map_mul,neg_mul,inv_mul_cancel₀ hc,map_neg,map_one]
  have hl := until_prime hk g he
  exact ⟨g,he,fun P => scaled_window (neg_ne_zero.mpr (inv_ne_zero hc)) hl P,J_collision hl⟩
end HassePolynomialMethod
