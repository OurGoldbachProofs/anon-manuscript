import K3TranscendentalBrauerAndZeroCycles.AllPrime
import K3TranscendentalBrauerAndZeroCycles.BinaryDivisor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Family

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ)

omit [Fact ℓ.Prime] in
theorem local_norm_dvd {v : ℕ} [Fact v.Prime] (j : Branch ℓ)
    {K : Type*} [Field K] [Algebra ℚ_[v] K] [Module.Finite ℚ_[v] K]
    {x : K} (h : x^ℓ = (rad D L j : K)) :
    (ℓ : ℤ) ∣ (Module.finrank ℚ_[v] K : ℤ) * padicValRat v (rad D L j) := by
  have hn : Algebra.norm ℚ_[v] x ^ ℓ = (rad D L j : ℚ_[v]) ^ Module.finrank ℚ_[v] K := by
    rw [← map_pow,h,← map_intCast (algebraMap ℚ_[v] K),Algebra.norm_algebraMap]
  have he := congrArg Padic.valuation hn
  rw [Padic.valuation_pow,Padic.valuation_pow,Padic.valuation_intCast] at he
  rw [padicValRat.of_int]
  exact ⟨_,he.symm⟩

omit [Fact ℓ.Prime] in
theorem marked_degree {v : ℕ} [Fact v.Prime] {j : Branch ℓ}
    {K : Type*} [Field K] [Algebra ℚ_[v] K] [Module.Finite ℚ_[v] K]
    {x : K} (h : x^ℓ = (rad D L j : K)) (hv : v = mark D j) :
    ℓ ∣ Module.finrank ℚ_[v] K * L.length := by
  have he := local_norm_dvd D L j (v := v) h
  generalize Module.finrank ℚ_[v] K = n at he ⊢
  cases j with
  | none =>
    rw [hv,mark,right_val,mul_one,Int.natCast_dvd_natCast] at he
    exact dvd_mul_of_dvd_left he _
  | some i =>
    rw [hv,mark,left_val,← Nat.cast_mul,Int.natCast_dvd_natCast,mul_add,
      Nat.dvd_add_right (dvd_mul_left _ _)] at he
    exact he

/-- Restriction of the constant symbol on the component of a local point. -/
theorem extension_evaluation {v : ℕ} [Fact v.Prime] {j : Branch ℓ}
    {K : Type*} [Field K] [Algebra ℚ_[v] K] [Module.Finite ℚ_[v] K]
    {x : K} (h : x^ℓ = (rad D L j : K)) :
    Module.finrank ℚ_[v] K • onBranch D L v j =
      Module.finrank ℚ_[v] K • (if v = D.r then ↑(L.length / ℓ : ℚ) else 0 : Circle) := by
  rw [branch_formula,smul_sub]
  by_cases he : v = mark D j
  · rw [ite_eq_left he, ← fraction_nat,← map_nsmul,nsmul_eq_mul,← Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff ..).mpr (marked_degree D L (v := v) h he),map_zero,sub_zero]
  · rw [ite_eq_right he,smul_zero,sub_zero]

/-- A local closed point presented by its field and a generating coordinate. -/
structure LocalClosed (v : ℕ) [Fact v.Prime] where
  K : Type
  [fieldK : Field K]
  [algebraK : Algebra ℚ_[v] K]
  [finiteK : Module.Finite ℚ_[v] K]
  j : Branch ℓ
  x : K
  equation : x^ℓ = (rad D L j : K)
  generates : Algebra.adjoin ℚ_[v] {x} = ⊤

attribute [instance] LocalClosed.fieldK LocalClosed.algebraK LocalClosed.finiteK

variable {v : ℕ} [Fact v.Prime]

def localSize (P : LocalClosed D L v) := Module.finrank ℚ_[v] P.K

def localPairing (v : ℕ) [Fact v.Prime] : ZeroCycle (LocalClosed D L v) →+ Circle :=
  weight fun P => localSize D L P • onBranch D L v P.j

theorem local_cycle_formula (z : ZeroCycle (LocalClosed D L v)) :
    localPairing D L v z = degree (localSize D L) z •
      (if v = D.r then ↑(L.length / ℓ : ℚ) else 0 : Circle) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zsmul]
  | single p n =>
    rw [localPairing,weight_single,degree,weight_single,localSize,extension_evaluation D L
      (v := v) p.equation,zsmul_eq_mul,Int.cast_id,mul_smul,natCast_zsmul]

theorem adelic_cycle_formula (z : ∀ p : ℕ, [Fact p.Prime] → ZeroCycle (LocalClosed D L p))
    (d : ℤ) (hd : ∀ p : ℕ, ∀ [Fact p.Prime], degree (localSize D L) (z p) = d) :
    (∀ p : ℕ, ∀ [Fact p.Prime], p ≠ D.r → localPairing D L p (z p) = 0) ∧
      localPairing D L D.r (z D.r) = d • (↑(L.length / ℓ : ℚ) : Circle) := by
  constructor
  · intro p hp hn
    rw [local_cycle_formula,ite_eq_right hn,smul_zero]
  · rw [local_cycle_formula,ite_eq_left rfl,hd]

end Family
end K3TranscendentalBrauerAndZeroCycles
end
