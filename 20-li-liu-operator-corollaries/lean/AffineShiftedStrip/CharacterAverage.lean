import AffineShiftedStrip.OperatorA
import AffineShiftedStrip.BinaryResonance

namespace AffineShiftedStrip.PrimeLayers
open Polynomial Finset Places ComplexConjugate
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

section Orthogonality
variable {R : Type*} [CommRing R] [Fintype R]

theorem conjugate_unit (χ : MulChar R ℂ) (u : Rˣ) :
    conj (χ u) = χ (↑(u⁻¹) : R) := by
  change star (χ u) = _
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]

variable [Fintype (MulChar R ℂ)]

theorem char_sum (x : R) :
    ∑ χ : MulChar R ℂ, χ x = if x = 1 then (Nat.card Rˣ:ℂ) else 0 := by
  by_cases h : x = 1
  · rw [h,ite_eq_left rfl]
    simp only [map_one,sum_const,card_univ,nsmul_eq_mul,mul_one, ← Nat.card_eq_fintype_card]
    exact congrArg Nat.cast (Nat.card_congr (MulChar.mulEquiv_units R ℂ).some.toEquiv)
  rw [ite_eq_right h]
  obtain ⟨η,hn⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ h
  refine eq_zero_of_mul_eq_self_left hn ?_
  simp only [mul_sum,← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective η) _ _ fun _ => rfl

theorem pair_orthogonality (c x y : R) (hy : IsUnit y) :
    ∑ χ : MulChar R ℂ, χ c * χ x * conj (χ y) =
      if y = c*x then (Nat.card Rˣ:ℂ) else 0 := by
  obtain ⟨v,rfl⟩ := hy
  simp only [conjugate_unit,← map_mul,char_sum,Units.mul_inv_eq_one]
  rw [eq_comm (a := c*x)]

end Orthogonality

variable {K : Type*} [Field K] [Fintype K] {h : K[X]}

def S (m : ℕ) (χ : MulChar (AdjoinRoot h) ℂ) :=
  ∑ A ∈ layer h m, (mangoldt A : ℂ)*χ (AdjoinRoot.mk h A)

theorem principal (h : K[X]) (m : ℕ) :
    S m (1 : MulChar (AdjoinRoot h) ℂ) = mass h m := by
  rw [S,mass,Complex.ofReal_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [MulChar.one_apply (unit_residue.mpr (layer_mem.mp ha).2),mul_one]

variable [Fintype (AdjoinRoot h)] [Fintype (MulChar (AdjoinRoot h) ℂ)]

theorem phase_sum (m n : ℕ) (c : K[X]) :
    (∑ χ : MulChar (AdjoinRoot h) ℂ, χ (AdjoinRoot.mk h c) * S m χ * conj (S n χ)) =
      (totient h:ℂ) * pairCount (layer h m) (layer h n) h c mangoldt := by
  unfold S pairCount
  simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul,
    apply_ite Complex.ofReal,Complex.ofReal_zero,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun B hB => ?_
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have hu := unit_residue.mpr (layer_mem.mp hB).2
  have he := pair_orthogonality (AdjoinRoot.mk h c) (AdjoinRoot.mk h A)
    (AdjoinRoot.mk h B) hu
  rw [← map_mul,AdjoinRoot.mk_eq_mk] at he
  have z := congrArg (fun x : ℂ => x * (mangoldt A:ℂ) * mangoldt B) he
  simp only [sum_mul] at z
  refine Eq.trans ?_ (z.trans ?_)
  · apply sum_congr rfl
    intro χ _
    ring
  rw [totient,Complex.ofReal_natCast]
  split_ifs <;> ring

theorem character_A (hh : h.Monic) (m n : ℕ) :
    (∑ χ ∈ (univ : Finset (MulChar (AdjoinRoot h) ℂ)).erase 1,
      S m χ * conj (S n χ)) / (totient h:ℂ) =
      (pairCount (layer h m) (layer h n) h 1 mangoldt : ℂ) -
        (mass h m:ℂ)*mass h n/totient h := by
  have he := phase_sum (h := h) m n 1
  simp only [map_one,one_mul] at he
  have hp : (totient h:ℂ) ≠ 0 := by exact_mod_cast (totient_pos hh).ne'
  rw [sum_erase_eq_sub (mem_univ _),he,principal,principal,Complex.conj_ofReal,sub_div,
    mul_div_cancel_left₀ _ hp]

theorem character_B (hh : h.Monic) (m n : ℕ) (c : K[X]) :
    (∑ χ : MulChar (AdjoinRoot h) ℂ, (1 - ((χ (AdjoinRoot.mk h c)).re:ℂ)) *
      S m χ * conj (S n χ)) / (totient h:ℂ) =
      (pairCount (layer h m) (layer h n) h 1 mangoldt : ℂ) -
      ((pairCount (layer h m) (layer h n) h c mangoldt : ℂ) +
       pairCount (layer h n) (layer h m) h c mangoldt)/2 := by
  have he := phase_sum (h := h) m n 1
  simp only [map_one,one_mul] at he
  have hp : (totient h:ℂ) ≠ 0 := by exact_mod_cast (totient_pos hh).ne'
  have hs := congrArg (starRingEnd ℂ) (phase_sum (h := h) n m c)
  simp only [map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply] at hs
  have eq (χ : MulChar (AdjoinRoot h) ℂ) : (1 - ((χ (AdjoinRoot.mk h c)).re:ℂ)) *
      S m χ * conj (S n χ) = S m χ * conj (S n χ) -
      (χ (AdjoinRoot.mk h c)*S m χ*conj (S n χ) +
       conj (χ (AdjoinRoot.mk h c))*conj (S n χ)*S m χ)/2 := by
    rw [Complex.re_eq_add_conj]
    ring
  simp only [eq,sum_sub_distrib,← sum_div,sum_add_distrib,he,hs,phase_sum]
  field_simp

theorem binary_weight (A : Binary.RingPoly) : mangoldt A = Binary.mangoldt A := by
  by_cases hx : ∃ P : Place (ZMod 2), ∃ i : ℕ, 0 < i ∧ A = P.1^i
  · obtain ⟨P,i,hi,rfl⟩ := hx
    rw [prime_weight P hi,Binary.baseValue P.2.1 P.2.2.prime hi]
    rfl
  have hn : ¬∃ p, Binary.powerBase A p := by
    rintro ⟨p,hp,hq,i,hi,he⟩
    exact hx ⟨⟨p,hp,hq.irreducible⟩,i,hi,he⟩
  rw [mangoldt,dite_eq_right hx,Binary.mangoldt,dite_eq_right hn]

theorem binary_pairs (h c : Binary.RingPoly) (m n : ℕ) :
    pairCount (layer h m) (layer h n) h c mangoldt = Binary.Pmn h c m n := by
  have he (j : ℕ) : layer h j = Binary.unitsLayer h j := by
    ext A
    rw [layer_mem,Binary.layerSpec]
  rw [he,he,funext binary_weight]
  rfl

theorem binary_character_resonance (h P : Binary.RingPoly) (hh : h.Monic)
    [Fintype (AdjoinRoot h)] [Fintype (MulChar (AdjoinRoot h) ℂ)]
    (hm : P.Monic) (hp : Prime P) (hn : ¬P ∣ h) (hs : 3*P.natDegree < h.natDegree) :
    let g := P.natDegree
    (∑ χ : MulChar (AdjoinRoot h) ℂ, (1 - ((χ (AdjoinRoot.mk h P)).re:ℂ)) *
      S g χ * conj (S (2*g) χ)) / (totient h:ℂ) = -(g:ℂ)^2/2 := by
  obtain ⟨fwd,rev,id⟩ := Binary.exactCounts h P hm hp hn hs
  dsimp only
  rw [character_B hh,binary_pairs,binary_pairs,binary_pairs,fwd,rev,id]
  push_cast
  ring

end
end AffineShiftedStrip.PrimeLayers
