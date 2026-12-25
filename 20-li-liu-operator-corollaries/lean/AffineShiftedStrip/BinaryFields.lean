import AffineShiftedStrip.BinaryPolynomial
import AffineShiftedStrip.Kloosterman

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Binary
noncomputable section
open Polynomial Finset Kloosterman


theorem leading (d x : ℕ) (hl : 2^d ≤ x) (hu : x < 2^(d+1)) :
    (decode x).Monic ∧ (decode x).natDegree = d := by
  induction d generalizing x with
  | zero =>
    rw [show x = 1 by norm_num at hl hu;omega,decodeOne]
    exact ⟨monic_one,natDegree_one⟩
  | succ d ih =>
    rw [pow_succ] at hl
    rw [pow_succ,pow_succ] at hu
    obtain ⟨hm,hd⟩ := ih (x/2) (by omega) (by omega)
    have h : (x:F).natDegree < (X*decode (x/2)).natDegree := by
      rw [natDegree_natCast,natDegree_X_mul hm.ne_zero];omega
    rw [decodeStep,natDegree_add_eq_right_of_natDegree_lt h,natDegree_X_mul hm.ne_zero,hd]
    exact ⟨(monic_X.mul hm).add_of_right (degree_lt_degree h),rfl⟩

theorem bitRule (x i : ℕ) (h : x < 2^(i+1)) :
    x.testBit i = decide (2^i ≤ x) := by
  by_cases hl : 2^i ≤ x
  · rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt_le
      (by simpa using hl : 1*2^i ≤ x) (by rw [pow_succ] at h;omega),decide_eq_true hl]
    rfl
  · rw [Nat.testBit_eq_false_of_lt (by omega),decide_eq_false hl]

theorem reduction (d h x : ℕ) (hl : 2^d ≤ h) (hu : h < 2^(d+1)) (hx : x < 2^d) :
    (if 2*x < 2^d then 2*x else (2*x) ^^^ h) < 2^d := by
  split
  next h => exact h
  next hn =>
    have ht : 2*x < 2^(d+1) := by rw [pow_succ];omega
    have he := bitRule _ _ (Nat.xor_lt_two_pow ht hu)
    rw [Nat.testBit_xor,bitRule _ _ ht,bitRule _ _ hu,decide_eq_true hl,
      decide_eq_true (not_lt.mp hn)] at he
    simpa using he.symm

theorem mulBound (d h x y : ℕ) (hl : 2^d ≤ h) (hu : h < 2^(d+1)) (hx : x < 2^d) :
    mul d h x y < 2^d := by
  suffices ∀ n x y, x < 2^d → product (2^d) h n x y < 2^d from this d x y hx
  intro n
  induction n with
  | zero => intros;simp [product]
  | succ n ih =>
    intro x y hx
    rw [product]
    apply Nat.xor_lt_two_pow
    · split <;> first | exact hx | positivity
    · exact ih _ _ (reduction d h x hl hu hx)

theorem nonzeroMem (d x : ℕ) :
    x ∈ nonzero d ↔ x ≠ 0 ∧ x < 2^d := by
  simp only [nonzero,residues,List.drop_one,List.tail_range,List.mem_range',one_mul]
  exact ⟨fun ⟨i,hi,h⟩ => by omega,fun _ => ⟨x-1,by omega,by omega⟩⟩

theorem inverseSpec (d h x : ℕ) (hx : x ∈ units d h) :
    inverse d h x ∈ nonzero d ∧ mul d h x (inverse d h x) = 1 := by
  have hv := (List.mem_filter.mp hx).2
  unfold inverse at hv ⊢
  cases he : (nonzero d).find? (fun y => mul d h x y == 1) with
  | none => simp [he] at hv
  | some y =>
    have hv' := List.find?_some he
    exact ⟨List.mem_of_find?_eq_some he,by simpa using hv'⟩

abbrev QuotRing (h : ℕ) := AdjoinRoot (decode h)
def residue (h x : ℕ) := AdjoinRoot.mk (decode h) (decode x)

structure Model (d h : ℕ) : Prop where
  hd : 0 < d
  hp : h ∈ primes d

namespace Model
variable {d h : ℕ} (A : Model d h)
include A

theorem bounds : 2^d ≤ h ∧ h < 2^(d+1) := by
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.mem_filter.mp A.hp).1
  rw [residues,List.mem_range] at hx
  rw [pow_succ];omega

theorem degree : (decode h).Monic ∧ (decode h).natDegree = d :=
  leading d h A.bounds.1 A.bounds.2

abbrev finite (a : Model d h) : Fintype (QuotRing h) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' a.degree.1).equivFun.toEquiv.symm

theorem size [Fintype (QuotRing h)] : Fintype.card (QuotRing h) = 2^d := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' A.degree.1).equivFun.toEquiv,
    Fintype.card_fun,ZMod.card,Fintype.card_fin,A.degree.2]

theorem nz (x : ℕ) (hx : x < 2^d) : residue h x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · rintro hn rfl
    exact hn (by simp [residue,decodeZero])
  intro hne he
  obtain ⟨hm,hl⟩ := leading _ x (Nat.pow_log_le_self 2 hne)
    (Nat.lt_pow_succ_log_self (by decide : 1<2) x)
  have ht := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp he) hm.ne_zero
  rw [A.degree.2,hl] at ht
  exact (not_lt.mpr ht) (Nat.log_lt_of_lt_pow hne hx)

theorem injective (x y : ℕ) (hx : x < 2^d) (hy : y < 2^d)
    (he : residue h x = residue h y) : x = y := by
  apply Nat.xor_eq_zero_iff.mp
  by_contra hn
  apply (A.nz _ (Nat.xor_lt_two_pow hx hy)).mpr hn
  rw [residue,decodeXor,← CharTwo.sub_eq_add,map_sub]
  exact sub_eq_zero.mpr he

theorem surjective (x : QuotRing h) : ∃ i < 2^d, residue h i = x := by
  let _ := A.finite
  have hf : Function.Bijective (fun i : Fin (2^d) => residue h i.val) := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,A.size]
    exact ⟨fun i j hij => Fin.ext (A.injective _ _ i.isLt j.isLt hij),rfl⟩
  obtain ⟨i,hi⟩ := hf.2 x
  exact ⟨i.val,i.isLt,hi⟩

theorem unitList (x : ℕ) : x ∈ units d h ↔ x ≠ 0 ∧ x < 2^d := by
  rw [units,List.mem_filter,← nonzeroMem]
  exact ⟨And.left,fun hi => ⟨hi,List.all_eq_true.mp (List.mem_filter.mp A.hp).2 x hi⟩⟩

theorem unitOfIndex (x : ℕ) (hx : x ≠ 0 ∧ x < 2^d) :
    residue h x * residue h (inverse d h x) = 1 := by
  have hh := inverseSpec d h x ((A.unitList x).mpr hx)
  have ht := multiplyCorrect d h x _ ((nonzeroMem _ _).mp hh.1).2
  rw [hh.2,decodeOne] at ht
  have he := AdjoinRoot.mk_eq_mk.mpr ht
  rw [map_mul,map_one] at he
  exact he.symm

theorem fieldUnit (x : QuotRing h) (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨i,hi,rfl⟩ := A.surjective x
  exact ⟨Units.mkOfMulEqOne _ _ (A.unitOfIndex i ⟨(A.nz _ hi).mp hx,hi⟩),rfl⟩

end Model
end
end AffineShiftedStrip.Binary
