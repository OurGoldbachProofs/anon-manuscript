import Mathlib
import AffineShiftedStrip.BinaryWitnesses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Binary

open Polynomial Finset
noncomputable section

abbrev F := Polynomial (ZMod 2)

/-- Binary digits as coefficients, the lowest bit first. -/
def decode (n : ℕ) : F :=
  if n = 0 then 0 else (n : F) + X * decode (n/2)
termination_by n
decreasing_by omega

theorem decodeZero : decode 0 = 0 := by rw [decode];simp

theorem decodeStep (n : ℕ) : decode n = (n : F) + X*decode (n/2) := by
  by_cases h : n = 0
  · simp [h,decodeZero]
  rw [decode,ite_eq_right h]

theorem decodeXor (x y : ℕ) : decode (x ^^^ y) = decode x + decode y := by
  have hcast (t : ℕ) : (↑(t%2) : F) = t := by
    have h := congrArg (fun i : ℕ => (i:F)) (Nat.div_add_mod t 2)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_add] using h
  by_cases h : x+y = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp [decodeZero]
  have ht : (↑(x ^^^ y) : F) = x+y := by
    rw [← hcast,Nat.xor_mod_two_eq,hcast,Nat.cast_add]
  rw [decodeStep (x ^^^ y),Nat.xor_div_two,decodeXor (x/2) (y/2),ht,decodeStep x,decodeStep y]
  ring
termination_by x+y
decreasing_by omega

theorem decodeDouble (x : ℕ) : decode (2*x) = X*decode x := by
  rw [decodeStep,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  simp [CharTwo.two_eq_zero]

theorem decodeOne : decode 1 = 1 := by
  rw [decodeStep,show 1/2=0 by rfl,decodeZero];simp

theorem decodeLayer :
    decode 2 = X ∧ decode 3 = X+1 ∧ decode 6 = X*(X+1) := by
  have h : decode 2 = X := by
    change decode (2*1) = X
    rw [decodeDouble,decodeOne,mul_one]
  have ht : decode 3 = X+1 := by rw [show 3 = 2 ^^^ 1 by rfl,decodeXor,h,decodeOne]
  exact ⟨h,ht,by rw [show 6 = 2*3 by rfl,decodeDouble,ht]⟩

theorem productCorrect (Q h d x y : ℕ) (hy : y < 2^d) :
    decode h ∣ decode (product Q h d x y) - decode x * decode y := by
  induction d generalizing x y with
  | zero =>
    have : y = 0 := by simpa using hy
    simp [this,product,decodeZero]
  | succ d ih =>
    let t := if 2*x < Q then 2*x else (2*x) ^^^ h
    rw [pow_succ] at hy
    obtain ⟨m,hm⟩ := ih t (y/2) (by omega)
    have ht : decode h ∣ decode t - X*decode x := by
      unfold t
      split <;> simp [decodeXor,decodeDouble]
    obtain ⟨n,hn⟩ := ht
    have hs : decode (if y % 2 == 0 then 0 else x) = decode x*(y : F) := by
      have hp := congrArg (fun i : ℕ => (i:F)) (Nat.div_add_mod y 2)
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,
        zero_mul,zero_add] at hp
      rw [← hp]
      rcases Nat.mod_two_eq_zero_or_one y with hz|hz <;> simp [hz,decodeZero]
    rw [product,decodeXor,hs,decodeStep y]
    refine ⟨m+n*decode (y/2),?_⟩
    change _ + decode (product Q h d t (y/2)) - _ = _
    linear_combination hm + decode (y/2)*hn

theorem multiplyCorrect (d h x y : ℕ) (hy : y < 2^d) :
    decode h ∣ decode (mul d h x y) - decode x * decode y :=
  productCorrect _ _ _ _ _ hy

def degreeOne : Finset F := {X, X+1}

theorem monicsDegreeOne (f : F) :
    f ∈ degreeOne ↔ f.Monic ∧ f.natDegree = 1 := by
  constructor
  · intro h
    simp only [degreeOne,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨monic_X,natDegree_X⟩
    exact ⟨by simpa using (monic_X_add_C (1:ZMod 2)),
      by simp⟩
  rintro ⟨hm,hd⟩
  have he := eq_X_add_C_of_degree_eq_one (show f.degree = 1 by
    rw [degree_eq_natDegree hm.ne_zero,hd];rfl)
  rw [hm.leadingCoeff,C_1,one_mul] at he
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
  rcases h (f.coeff 0) with h'|h' <;> rw [h'] at he <;> simp [he,degreeOne]

theorem translationPair (h : F) (hd : 2 < h.natDegree) (f g : F)
    (hf : f ∈ degreeOne) (hg : g ∈ degreeOne) :
    h ∣ g-(f+1) ↔ g = f+1 := by
  refine ⟨fun hdiv => ?_,by rintro rfl; simp⟩
  by_contra he
  have hdeg := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr he)
  have hlow := natDegree_sub_le g (f+1)
  have hplus := natDegree_add_le f 1
  have hx := (monicsDegreeOne f).mp hf
  have hy := (monicsDegreeOne g).mp hg
  rw [natDegree_one] at hplus
  omega

open scoped Classical in
theorem equalityPairs (h : F) (hd : 2 < h.natDegree)
    (hu : IsCoprime X h) (hv : IsCoprime (X+1) h) :
    ((degreeOne ×ˢ degreeOne).filter fun z => IsCoprime z.1 h ∧ IsCoprime z.2 h ∧
      h ∣ z.2-(z.1+1)) = {(X,X+1),(X+1,X)} := by
  classical
  ext z
  by_cases hz : z ∈ degreeOne ×ˢ degreeOne
  · obtain ⟨hf,hg⟩ := mem_product.mp hz
    rw [mem_filter,translationPair h hd z.1 z.2 hf hg,and_iff_right hz]
    rcases z with ⟨f,g⟩
    simp only [degreeOne,mem_insert,mem_singleton] at hf hg
    rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;>
      simp [hu,hv,add_assoc,CharTwo.add_self_eq_zero]
  · rw [mem_filter]
    simp only [mem_insert,mem_singleton]
    constructor
    · tauto
    rintro (rfl|rfl) <;> simp [degreeOne] at hz

end
end AffineShiftedStrip.Binary
