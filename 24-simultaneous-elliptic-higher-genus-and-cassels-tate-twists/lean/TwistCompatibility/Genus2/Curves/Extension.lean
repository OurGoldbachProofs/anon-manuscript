import TwistCompatibility.Genus2.Curves.LocalBasis
import Mathlib.FieldTheory.Finite.GaloisField

namespace TwistCompatibility.Genus2.Curves

open Module Submodule

noncomputable section

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

def first (i : Fin n) : Fin (2*n) := ⟨i.val, by omega⟩
def second (i : Fin n) : Fin (2*n) := ⟨n+i.val, by omega⟩

def toField (ω : K) (v : Fin (2*n) → ZMod 2) : Fin n → K :=
  let f := ZMod.castHom (dvd_refl 2) K
  fun i => f (v (first i)) + ω * f (v (second i))

def extensionMatrix (ω : K) (n : ℕ) (l : List ℕ) :
    Matrix (Fin l.length) (Fin n) K :=
  Matrix.of fun i => toField ω (bits (2*n) (l.get i))

theorem omega_coordinates (x : ℕ) (hx : x < 2^(2*n)) (i : Fin n) :
    bits (2*n) (timesOmega n x) (first i) = bits (2*n) x (second i) ∧
    bits (2*n) (timesOmega n x) (second i) =
      bits (2*n) x (first i) + bits (2*n) x (second i) := by
  have hb : x >>> n < 2^n := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← two_mul]
    exact hx
  let y := (x % (2^n)) ^^^ (x >>> n)
  have he : timesOmega n x = 2^n * y + (x >>> n) := by
    simp only [timesOmega, Nat.shiftLeft_eq, y, Nat.mul_comm, Nat.add_comm]
  have h1 : bits (2*n) (timesOmega n x) (first i) = bits (2*n) x (second i) := by
    simp [bits, he, first, second, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_shiftRight]
    rfl
  refine ⟨h1, ?_⟩
  have e : bits (2*n) (timesOmega n x) (second i) = bits n y i := by
    simp [bits, he, second, Nat.testBit_two_pow_mul_add _ hb]
  rw [e, show y = _ from rfl, bits_xor]
  simp [bits, first, second, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rfl

theorem omega_decode (ω : K) (hw : ω^2 = 1+ω) (x : ℕ) (hx : x < 2^(2*n)) :
    toField ω (bits (2*n) (timesOmega n x)) =
      ω • toField ω (bits (2*n) x) := by
  funext i
  simp only [toField, Pi.smul_apply, smul_eq_mul, (omega_coordinates x hx i).1,
    (omega_coordinates x hx i).2, map_add]
  rw [mul_add, mul_add, ← mul_assoc ω ω, ← sq, hw, add_mul, one_mul]
  ring

theorem omega_rank (ω : K) (hw : ω^2 = 1+ω) (n : ℕ) (l : List ℕ)
    (hb : bounded (2*n) (l ++ l.map (timesOmega n)) = true)
    (hr : rankFour n l = 2*n) : (extensionMatrix ω n l).rank = n := by
  let f := ZMod.castHom (dvd_refl 2) K
  let S := span K (Set.range (extensionMatrix ω n l).row)
  have hbase : ∀ x ∈ l, toField ω (bits (2*n) x) ∈ S := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact subset_span (Set.mem_range_self (f := (extensionMatrix ω n l).row) i)
  have hbound := bounded_spec.mp hb
  unfold rankFour at hr
  rw [rank_span _ _ hbound] at hr
  have ht : rowSpace (2*n) (l ++ l.map (timesOmega n)) = ⊤ :=
    eq_top_of_finrank_eq (by simpa using hr)
  have hfull (v : Fin (2*n) → ZMod 2) : toField ω v ∈ S := by
    have hv : v ∈ rowSpace (2*n) (l ++ l.map (timesOmega n)) := by rw [ht]; trivial
    induction hv using span_induction with
    | mem x hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      rcases List.mem_append.mp hx with hm | hm
      · exact hbase x hm
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      rw [omega_decode ω hw y (hbound y (List.mem_append_left _ hy))]
      exact S.smul_mem _ (hbase y hy)
    | zero =>
      rw [show toField ω (n := n) 0 = 0 by ext; simp [toField]]
      exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [show toField ω (x+y) = toField ω x + toField ω y by
            ext; simp [toField]; ring]
      exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [show toField ω (a • x) = (f a) • toField ω x by
            ext; simp [toField, f]; ring]
      exact S.smul_mem _ hx
  have hs : S = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Fin n)).span_eq, span_le]
    rintro _ ⟨i,rfl⟩
    have h1 : toField ω (Pi.single (first i) 1) = Pi.single i 1 := by
      funext j
      have hneq : second j ≠ first i := by
        intro h
        have hh := congrArg Fin.val h
        simp [first,second] at hh
        omega
      have heq : first j = first i ↔ j = i := by simp [first, Fin.ext_iff]
      simp [toField, Pi.single_apply, hneq, heq]
    rw [Pi.basisFun_apply, ← h1]
    exact hfull _
  unfold S at hs
  rw [Matrix.rank_eq_finrank_span_row, hs]
  simp

theorem four_element_root : ∃ ω : GaloisField 2 2, ω^2 = 1+ω := by
  classical
  let F := GaloisField 2 2
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    decide
  have hs : ({(0 : F),1} : Finset F).card < (Finset.univ : Finset F).card := by simp [hc]
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  simp at hw
  have hp := FiniteField.pow_card_sub_one_eq_one w hw.1
  rw [hc] at hp
  change w^3 = 1 at hp
  have he : (w-1) * (w^2+w+1) = 0 := by
    rw [show (w-1) * (w^2+w+1) = w^3 - 1 by ring, hp, sub_self]
  have hz := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hw.2)
  refine ⟨w, ?_⟩
  rw [add_assoc, add_comm w 1] at hz
  exact (add_eq_zero_iff_eq_neg.mp hz).trans (CharTwo.neg_eq _)

theorem extension_witnesses : ∃ ω : GaloisField 2 2, ω^2 = 1+ω ∧
    (extensionMatrix ω 20 CurveG.witness).rank = 20 ∧
    (extensionMatrix ω 20 CurveF.witness).rank = 20 := by
  obtain ⟨ω,hw⟩ := four_element_root
  exact ⟨ω,hw, omega_rank ω hw _ _ CurveG.witness_bound CurveG.omega_full.2,
    omega_rank ω hw _ _ CurveF.witness_bound CurveF.omega_full.2⟩

end
end TwistCompatibility.Genus2.Curves
