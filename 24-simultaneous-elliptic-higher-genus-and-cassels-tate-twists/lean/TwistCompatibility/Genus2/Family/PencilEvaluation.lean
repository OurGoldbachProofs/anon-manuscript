import TwistCompatibility.Genus2.Family.PencilRows
import TwistCompatibility.Genus2.Curves.Extension

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Pencil

variable {K : Type} [Field K] [CharP K 2]

def coeff (a : ℕ) (j : Fin 20) : K := ZMod.castHom (dvd_refl 2) K (bits 20 a j)

def evaluate (z : K) (t : Term) (j : Fin 20) : K :=
  coeff t.a j + z * coeff t.b j + z^2 * coeff t.c j

def polynomialMatrix (z : K) (T : List Term) : Matrix (Fin T.length) (Fin 20) K :=
  Matrix.of fun i => evaluate z (T.get i)

theorem join (n x y : ℕ) (h : y < 2^n) (i : Fin n) :
    bits (2*n) (y + (x <<< n)) (first i) = bits n y i ∧
    bits (2*n) (y + (x <<< n)) (second i) = bits n x i := by
  have he : y + (x <<< n) = 2^n*x + y := by simp only [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
  simp [bits,he,first,second,Nat.testBit_two_pow_mul_add _ h]

theorem encoding_coordinates (t : Term) (h : valid t = true) (i : Fin 20) :
    bits 40 (encode t) (first i) = bits 20 (t.a ^^^ t.c) i ∧
    bits 40 (encode t) (second i) = bits 20 (t.b ^^^ t.c) i := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb := Nat.xor_lt_two_pow h.1.1 h.2
  exact join _ _ _ hb i

theorem evaluation (ω : K) (hω : ω^2 = 1+ω) (t : Term) (h : valid t = true) :
    toField ω (bits 40 (encode t)) = evaluate ω t := by
  funext i
  obtain ⟨h1,h2⟩ := encoding_coordinates t h i
  simp only [toField, h1,h2,bits_xor, Pi.add_apply, map_add, evaluate, coeff,hω]
  ring

theorem polynomial_rank (ω : K) (hω : ω^2 = 1+ω) (T : List Term) (h : T.all valid = true) :
    (polynomialMatrix ω T).rank = (extensionMatrix ω 20 (T.map encode)).rank := by
  have he : Set.range (polynomialMatrix ω T).row =
      Set.range (extensionMatrix ω 20 (T.map encode)).row := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp
        (List.mem_map_of_mem (f := encode) (List.get_mem T i))
      refine ⟨j,?_⟩
      change toField ω (bits 40 ((T.map encode).get j)) = evaluate ω (T.get i)
      rw [hj]
      exact evaluation ω hω _ (List.all_eq_true.mp h _ (List.get_mem T i))
    · rintro ⟨j,rfl⟩
      obtain ⟨t,ht,he⟩ := List.mem_map.mp (List.get_mem (T.map encode) j)
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      refine ⟨i,?_⟩
      change evaluate ω (T.get i) = toField ω (bits 40 ((T.map encode).get j))
      rw [← he]
      exact (evaluation ω hω _ (List.all_eq_true.mp h _ (List.get_mem T i))).symm
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row, he]

theorem full_rank : ∃ ω : GaloisField 2 2, ω^2 = 1+ω ∧
    (polynomialMatrix ω gTerms).rank = 20 ∧ (polynomialMatrix ω fTerms).rank = 20 := by
  obtain ⟨ω,hω,hg,hf⟩ := extension_witnesses
  refine ⟨ω,hω,?_,?_⟩
  · rw [polynomial_rank ω hω _ encoding.2.2.1,encoding.1,hg]
  · rw [polynomial_rank ω hω _ encoding.2.2.2,encoding.2.1,hf]

end TwistCompatibility.Genus2.Curves.Pencil
