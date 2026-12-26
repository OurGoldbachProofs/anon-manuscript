import NonSplitAllGenusTwist.RootFamily
import NonSplitAllGenusTwist.Symmetric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.CRT
open Polynomial Finset Equiv
noncomputable section

def low (n : ℕ) (a : ℕ → ℕ) : ℤ[X] :=
  ∑ i ∈ range n, C (a i : ℤ)*X^i

def model (n : ℕ) (a : ℕ → ℕ) : ℤ[X] := X^n + low n a

theorem degree_low (n : ℕ) (hn : 0 < n) (a : ℕ → ℕ) :
    (low n a).degree < n := by
  have e : (low n a).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    have := mem_range.mp hi
    omega
  apply degree_le_natDegree.trans_lt
  exact_mod_cast (show (low n a).natDegree < n by omega)

theorem coefficient (n : ℕ) (a : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    (model n a).coeff i = a i := by
  rw [model,coeff_add,coeff_X_pow,low,finsetSum_coeff]
  simp [hi.ne,hi]

/-- All residue polynomials have leading coefficient one. -/
theorem simultaneous (n : ℕ) (hn : 0 < n) (S : Finset ℕ)
    (prime : ∀ p ∈ S, Nat.Prime p) (d : ℕ → ℕ) (res : ℕ → ℕ → ℕ) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧
      ∀ i < n, ∀ p ∈ S, f.coeff i ≡ (res p i : ℤ) [ZMOD (p:ℤ) ^ d p] := by
  choose a _ ha using fun i : ℕ => Roots.largeCRT S prime d (fun p => res p i) 0
  refine ⟨model n a,monic_X_pow_add (degree_low n hn a),?_,?_⟩
  · have h := degree_low n hn a
    have e : (low n a).degree < (X^n : ℤ[X]).degree := by rw [degree_X_pow]; exact h
    exact natDegree_eq_of_degree_eq_some
      ((degree_add_eq_left_of_degree_lt e).trans (degree_X_pow n))
  intro i hi p hp
  rw [coefficient _ _ i hi,← Nat.cast_pow]
  exact Int.natCast_modEq_iff.mpr (ha i p hp)

/-- A CRT lift and three Dedekind witnesses force the full permutation group. -/
theorem realization {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (prime : ∀ p ∈ S, Nat.Prime p) (d : ℕ → ℕ) (res : ℕ → ℕ → ℕ)
    (group : ℤ[X] → Subgroup (Perm (Fin n)))
    (dedekind : ∀ f : ℤ[X], f.Monic → f.natDegree = n →
      (∀ i < n, ∀ p ∈ S, f.coeff i ≡ (res p i : ℤ) [ZMOD (p:ℤ)^d p]) →
      ∃ s ∈ group f, ∃ t ∈ group f, (∀ x y, ∃ k : ℕ, (s^k) x = y) ∧
        ∃ i, t i = i ∧ (∀ x y, x ≠ i → y ≠ i → ∃ k : ℕ, (t^k) x = y) ∧
        ∃ a b, a ≠ b ∧ swap a b ∈ group f) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧ group f = ⊤ ∧
      ∀ i < n, ∀ p ∈ S, f.coeff i ≡ (res p i : ℤ) [ZMOD (p:ℤ)^d p] := by
  obtain ⟨f,hf,nd,h⟩ := simultaneous n hn S prime d res
  obtain ⟨s,hs,t,ht,hc,i,hi,hl,a,b,ne,hab⟩ := dedekind f hf nd h
  exact ⟨f,hf,nd,Permutation.symmetric _ _ _ hs ht hc i hi hl a b ne hab,h⟩

/-- Apply Hensel to a scaled polynomial to force the prescribed precision. -/
theorem precise (f : ℤ_[2][X]) (a : ℤ_[2]) (m : ℕ)
    (small : ‖aeval a f‖ < ‖(2:ℤ_[2])^m‖ * ‖aeval a f.derivative‖^2) :
    ∃ z : ℤ_[2], aeval z f = 0 ∧ ‖z-a‖ < ‖(2:ℤ_[2])^m‖ := by
  let c : ℤ_[2] := 2^m
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have pos := norm_pos_iff.mpr hc
  have he (x : ℤ_[2]) : aeval x (C c * f) = c * aeval x f := by simp
  have hd : aeval a (C c * f).derivative = c * aeval a f.derivative := by
    simp [derivative_mul]
  have h : ‖aeval a (C c * f)‖ < ‖aeval a (C c * f).derivative‖^2 := by
    rw [he,hd,norm_mul,norm_mul,mul_pow,pow_two,mul_assoc]
    exact mul_lt_mul_of_pos_left small pos
  obtain ⟨z,hz,hl,_⟩ := hensels_lemma h
  rw [he,mul_eq_zero] at hz
  rw [hd,norm_mul] at hl
  exact ⟨z,hz.resolve_left hc,hl.trans_le
    (mul_le_of_le_one_right pos.le (PadicInt.norm_le_one _))⟩

theorem split_seed {n : ℕ} (f : ℤ_[2][X]) (a : Fin n → ℤ_[2]) (m : ℕ)
    (sep : ∀ i j, i ≠ j → 2*‖(2:ℤ_[2])^m‖ ≤ ‖a i - a j‖)
    (small : ∀ i, ‖aeval (a i) f‖ < ‖(2:ℤ_[2])^m‖ * ‖aeval (a i) f.derivative‖^2) :
    ∃ z : Fin n → ℤ_[2], Function.Injective z ∧
      ∀ i, aeval (z i) f = 0 ∧ ‖z i - a i‖ < ‖(2:ℤ_[2])^m‖ := by
  choose z hz hl using fun i => precise f (a i) m (small i)
  refine ⟨z,?_,fun i => ⟨hz i,hl i⟩⟩
  intro i j e
  by_contra hn
  have h := norm_add_le (a i - z i) (z i - a j)
  rw [sub_add_sub_cancel] at h
  rw [norm_sub_rev (a i) (z i),e] at h
  have ht := hl i
  rw [e] at ht
  linarith only [h,sep i j hn,ht,hl j]

end
end NonSplitAllGenusTwist.CRT
