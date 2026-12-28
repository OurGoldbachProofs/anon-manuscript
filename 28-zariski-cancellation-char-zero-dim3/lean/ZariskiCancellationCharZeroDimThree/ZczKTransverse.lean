import ZariskiCancellationCharZeroDimThree.ZczKChain
import ZariskiCancellationCharZeroDimThree.ZczKShears
import ZariskiCancellationCharZeroDimThree.ZczKRegular
import ZariskiCancellationCharZeroDimThree.ZczKOpenChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k : Type} [Field k]

theorem fixedNumerator {f : A k} {p : P k} {n : ℕ}
    (hf : f ∈ ML k (A k)) (hp : ev k p = x k^n*f)
    (D : Vec k (A k)) (hd : IsLND (k := k) (A := A k) D) (hx : D (x k) = 0) : D (ev k p) = 0 := by
  rw [hp, Derivation.leibniz, mem_ML.mp hf D hd, Derivation.leibniz_pow, hx,
    smul_zero, smul_zero, smul_zero, smul_zero, add_zero]

theorem transverse [CharZero k] {f : A k} {p : P k} {n : ℕ}
    (hf : f ∈ ML k (A k)) (hp : ev k p = x k^n*f) :
    ∀ j : Fin 4, j ≠ 0 → MvPolynomial.pderiv j p = 0 := by
  intro j hj
  let : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  apply ev_inj
  rw [map_zero]
  fin_cases j
  · exact (hj rfl).elim
  · obtain ⟨D,hd,hx,hy,ht,hw⟩ := shearY k
    have h := fixedNumerator hf hp D hd hx
    rw [chain_ev, hx,hy,ht,hw,mul_zero,mul_zero,mul_zero,add_zero,add_zero,zero_add] at h
    exact cancelX 2 _ 0 ((mul_comm (x k^2) _).trans (h.trans (mul_zero _).symm))
  · obtain ⟨D,hd,hx,hy,ht,hw⟩ := shearT k
    have h := fixedNumerator hf hp D hd hx
    rw [chain_ev,hx,hy,ht,hw,mul_zero,mul_zero,mul_zero,add_zero,zero_add,zero_add] at h
    exact cancelX 2 _ 0 ((mul_comm (x k^2) _).trans (h.trans (mul_zero _).symm))
  · obtain ⟨D,hd,hx,hy,ht,hw⟩ := shearW k
    have h := fixedNumerator hf hp D hd hx
    rw [chain_ev,hx,hy,ht,hw,mul_zero,mul_zero,mul_zero,mul_one,zero_add,zero_add,zero_add] at h
    exact h

end

end ZariskiCancellationCharZeroDimThree.Cubic
