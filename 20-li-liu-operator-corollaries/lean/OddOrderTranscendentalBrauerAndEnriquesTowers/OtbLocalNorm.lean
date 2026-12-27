import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbArtinCharacter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ)

/-- Matrix of multiplication by ∑ xᵢ Tⁱ in the basis 1,T,…,T^(ℓ−1)
with T^ℓ = r. Reducing at the conductor kills every wraparound. -/
def multMatrix (x : ℕ → ℤ_[D.r]) : Matrix (Fin ℓ) (Fin ℓ) ℤ_[D.r] :=
  Matrix.of fun i j =>
    if j.val ≤ i.val then x (i.val-j.val) else D.r * x (ℓ+i.val-j.val)

def orderNorm (x : ℕ → ℤ_[D.r]) := (multMatrix D x).det

omit [Fact ℓ.Prime] in
theorem reduce_norm (x : ℕ → ℤ_[D.r]) :
    PadicInt.toZMod (orderNorm D x) = PadicInt.toZMod (x 0) ^ ℓ := by
  have ht : (PadicInt.toZMod.mapMatrix (multMatrix D x)).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    change PadicInt.toZMod (multMatrix D x i j) = 0
    simp [multMatrix,show ¬ j ≤ i from not_le.mpr hij]
  rw [orderNorm,RingHom.map_det,Matrix.det_of_isLowerTriangular _ ht]
  have hd (i : Fin ℓ) :
      PadicInt.toZMod.mapMatrix (multMatrix D x) i i = PadicInt.toZMod (x 0) := by
    change PadicInt.toZMod (multMatrix D x i i) = _
    simp [multMatrix]
  simp only [hd, Finset.prod_const, Finset.card_univ,Fintype.card_fin]

omit [Fact ℓ.Prime] in
theorem scalar_norm (u : ℤ_[D.r]) :
    orderNorm D (fun i => if i = 0 then u else 0) = u^ℓ := by
  have ht : (multMatrix D (fun i => if i = 0 then u else 0)).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    have he : ℓ+i.val-j.val ≠ 0 := by omega
    simp [multMatrix,show ¬ j ≤ i from not_le.mpr hij,he]
  rw [orderNorm,Matrix.det_of_isLowerTriangular _ ht]
  simp [multMatrix]

theorem exact_norm (j : Branch ℓ) (k : ℕ) :
    (∃ x, orderNorm D x = (mark D j : ℤ_[D.r])^k) ↔ ℓ ∣ k := by
  constructor
  · rintro ⟨x,hx⟩
    have he := reduce_norm D x
    rw [hx,map_pow,map_natCast] at he
    have hu : PadicInt.toZMod (x 0) ≠ 0 := by
      intro hz
      rw [hz,zero_pow (Fact.out : ℓ.Prime).ne_zero] at he
      exact pow_ne_zero _ (mark_unit D j) he
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [← mark_pow D j k,he,character_pow D hu,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  · rintro ⟨n,rfl⟩
    rw [mul_comm,pow_mul]
    exact ⟨_,scalar_norm D _⟩

theorem norm_period (j : Branch ℓ) {k : ℕ} (h : ¬ℓ ∣ k) (n : ℕ) :
    (∃ x, orderNorm D x = ((mark D j : ℤ_[D.r])^k)^n) ↔ ℓ ∣ n := by
  rw [← pow_mul,exact_norm,(Fact.out : ℓ.Prime).dvd_mul,or_iff_right h]

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
