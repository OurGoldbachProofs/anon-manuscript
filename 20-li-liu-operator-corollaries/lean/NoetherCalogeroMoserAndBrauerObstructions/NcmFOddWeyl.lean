import NoetherCalogeroMoserAndBrauerObstructions.NcmCTypeD
import NoetherCalogeroMoserAndBrauerObstructions.NcmCBinaryAction
import NoetherCalogeroMoserAndBrauerObstructions.NcmFOddCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed

variable (k : Type*) [Field k] (n : ℕ)

theorem odd_B_rational (h₂ : (2 : k) ≠ 0) (ho : Odd n) :
    Nonempty (typeBPlus k n ≃ₐ[k] ratField k n) := by
  rw [typeBPlus_eq k n h₂]
  have h := odd_cover_equiv k n ho 1
    (symField k n) le_rfl (scale_sym k n) (symmetricEquiv k n)
  rw [pow_one] at h
  exact h

theorem small_D_plus (hn : n < 2) : typeDPlus k n = typeD k n := by
  unfold typeDPlus typeD
  congr 1
  funext π ε
  let : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
  have he : π = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
  simp [he]

theorem odd_D_rational (h₂ : (2 : k) ≠ 0) (ho : Odd n) :
    Nonempty (typeDPlus k n ≃ₐ[k] ratField k n) := by
  by_cases hn : 2 ≤ n
  · rw [typeDPlus_eq k n h₂, signed_double_delta k n hn h₂]
    have h := odd_cover_equiv k n ho 0
      (altField k n) (symField_le_altField k n) (scale_alt k n hn h₂) (alternatingEquiv k n)
    rw [pow_zero, mul_one] at h
    exact h
  · rw [small_D_plus k n (by omega)]
    exact ⟨typeDEquiv k n h₂ ho.pos⟩

theorem noether_even_determinant_B (hn : 1 ≤ n) :
    Nonempty (typeBPlus k n ≃ₐ[k] ratField k n) := by
  by_cases h : (2 : k) = 0
  · let : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    rw [binaryBPlus k n hn]
    exact ⟨symmetricEquiv k n⟩
  rcases Nat.even_or_odd n with he | ho
  · have hn' : 2 ≤ n := by obtain ⟨m,hm⟩ := he; omega
    exact ⟨typeBPlusEvenEquiv k n h hn' he⟩
  · exact odd_B_rational k n h ho

theorem noether_even_determinant_D (hn : 1 ≤ n) :
    Nonempty (typeDPlus k n ≃ₐ[k] ratField k n) := by
  by_cases h : (2 : k) = 0
  · let : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
    rw [binaryDPlus k n]
    exact ⟨alternatingEquiv k n⟩
  rcases Nat.even_or_odd n with he | ho
  · have hn' : 2 ≤ n := by obtain ⟨m,hm⟩ := he; omega
    exact ⟨typeDPlusEvenEquiv k n h hn' he⟩
  · exact odd_D_rational k n h ho

end

end NoetherCalogeroMoserAndBrauerObstructions
