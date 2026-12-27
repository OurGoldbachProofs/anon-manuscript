import HassePolynomialMethod.CyclicSlices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {K : Type*} [Field K] {p e q d : ℕ} [Fact p.Prime] [CharP K p]

theorem at_one_power (p e : ℕ) [Fact p.Prime] [CharP K p] :
    (X - 1 : K[X]) ^ (p ^ e) = X ^ (p ^ e) - 1 := by
  rw [sub_pow_char_pow _ _ e (p := p), one_pow]

theorem cyclic_jets (hq : q = p ^ e) (P : K[X]) :
    (∀ b < q, slice q b P = 0) ↔ ∀ j < q, (hasseDeriv j P).eval 1 = 0 := by
  subst q
  rw [all_slices (pow_pos (Fact.out : Nat.Prime p).pos _),← at_one_power,← jet_dvd,C_1]

theorem leading_jet (d : ℕ) (Q : K[X]) :
    (hasseDeriv d ((X-1) ^ d * Q)).eval 1 = Q.eval 1 := by
  rw [← taylor_coeff,taylor_mul,taylor_pow,show taylor (1 : K) (X-1) = X by
    simp]
  exact (by simpa only [zero_add,taylor_coeff_zero] using coeff_X_pow_mul (taylor 1 Q) d 0)

theorem exact_order {Q : K[X]} (h : Q.eval 1 ≠ 0) (d m : ℕ) :
    (X-1) ^ m ∣ (X-1) ^ d * Q ↔ m ≤ d := by
  constructor
  · intro hd
    by_contra! lt
    have he := jet_dvd 1 m ((X-1) ^ d * Q)
    rw [C_1] at he
    exact h ((leading_jet d Q).symm.trans (he.mp hd d lt))
  · exact fun le => dvd_mul_of_dvd_left (pow_dvd_pow _ le) _

theorem cyclic_boundary (hq : q = p ^ e) (d : ℕ) {Q : K[X]} (h : Q.eval 1 ≠ 0) :
    (∀ b < q, slice q b ((X-1)^d * Q) = 0) ↔ q ≤ d := by
  subst q
  rw [all_slices (pow_pos (Fact.out : Nat.Prime p).pos _),← at_one_power,exact_order h]

theorem top_basis (hq : q = p ^ e) :
    (X - 1 : K[X]) ^ (q-1) = ∑ j ∈ range q, X ^ j := by
  have hp : 0 < q := hq ▸ pow_pos (Fact.out : Nat.Prime p).pos _
  apply mul_right_cancel₀ (show (X - 1 : K[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1 : K))
  rw [← pow_succ,Nat.sub_add_cancel hp,geom_sum_mul,hq,at_one_power]

theorem edge_slice (hq : q = p ^ e) {b : ℕ} (hb : b < q) (Q : K[X]) :
    slice q b ((X-1) ^ (q-1) * Q) = Q.eval 1 := by
  have hq' : 0 < q := Nat.zero_lt_of_lt hb
  have hd : (X - 1) ∣ Q - C (Q.eval 1) := by
    rw [← C_1 (R := K),dvd_iff_isRoot]
    show eval 1 _ = 0
    rw [eval_sub,eval_C,sub_self]
  have hv : X ^ q - 1 ∣ (X-1) ^ (q-1) * Q - C (Q.eval 1) * (X-1) ^ (q-1) := by
    rw [mul_comm (C _),← mul_sub]
    have hx : (X-1 : K[X]) ^ (q-1) * (X-1) = X ^ q - 1 := by
      rw [← pow_succ,Nat.sub_add_cancel hq',hq,at_one_power]
    rw [← hx]
    exact mul_dvd_mul_left _ hd
  rw [slice,modByMonic_eq_of_dvd_sub (cyc_monic _ hq') hv,← slice,slice_scale,top_basis hq,
    slice_sum,sum_eq_single_of_mem b (mem_range.mpr hb)]
  · rw [slice_power hq',Nat.mod_eq_of_lt hb,ite_eq_left rfl,mul_one]
  · intro j hj ne
    rw [slice_power hq',Nat.mod_eq_of_lt (mem_range.mp hj),ite_eq_right ne]

theorem edge_or_zero (hq : q = p ^ e) (d : ℕ) (hd : q ≤ d + 1) {b : ℕ}
    (hb : b < q) (Q : K[X]) :
    slice q b ((X-1)^d * Q) = if d+1 = q then Q.eval 1 else 0 := by
  split
  · rw [show d = q - 1 by omega,edge_slice hq hb]
  · apply (all_slices (Nat.zero_lt_of_lt hb) _).mpr _ b hb
    rw [hq,← at_one_power]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

/-- Every residue sum from the first q derivatives at the unique ordinary root. -/
theorem jet_to_slice (hq : q = p ^ e) (P : K[X]) (b : ℕ) :
    slice q b P = ∑ j ∈ range q,
      (hasseDeriv j P).eval 1 * ((-1 : K) ^ (j-b) * (j.choose b : K)) := by
  have hp : 0 < q := hq ▸ pow_pos (Fact.out : Nat.Prime p).pos _
  let g : K[X] := X^q - 1
  let R := P %ₘ g
  have hd : g.natDegree = q := by simpa [g] using natDegree_X_pow_sub_C (n := q) (1 : K)
  have ne : g ≠ 1 := by intro h; rw [h,natDegree_one] at hd; omega
  have hr : (taylor 1 R).natDegree < q := by
    rw [natDegree_taylor]
    exact (natDegree_modByMonic_lt P (cyc_monic _ hp) ne).trans_eq hd
  have dv : (X-C 1)^q ∣ P - R := by
    have eg : (X-C 1)^q = g := by rw [C_1,hq,at_one_power]; simp [g,hq]
    rw [eg]
    exact ⟨P /ₘ g,by rw [sub_eq_iff_eq_add']; exact (modByMonic_add_div _ _).symm⟩
  have hh : R = taylor (-1) (taylor 1 R) := by rw [taylor_taylor,neg_add_cancel,taylor_zero]
  change R.coeff b = _
  rw [hh,as_sum_range_C_mul_X_pow' _ hr,map_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  have he := (jet_dvd 1 q _).mp dv _ (mem_range.mp hj)
  rw [map_sub,eval_sub,sub_eq_zero] at he
  rw [taylor_mul,taylor_C,taylor_X_pow,coeff_C_mul,coeff_X_add_C_pow,taylor_coeff,he]
end HassePolynomialMethod
