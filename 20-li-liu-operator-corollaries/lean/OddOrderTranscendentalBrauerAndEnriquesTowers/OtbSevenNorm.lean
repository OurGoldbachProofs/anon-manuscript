import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbNormAtlas
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbRoots
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbZeroCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Seven
instance prime : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Z := ℤ_[7]
abbrev Q := ℚ_[7]
abbrev red : Z →+* ZMod 7 := PadicInt.toZMod

def logCube (a : ZMod 7) : ZMod 3 := if a^2=2 then 1 else if a^2=4 then 2 else 0

theorem frobenius : ∀ a : ZMod 7, a ≠ 0 →
    a^2=2^(logCube a).val ∧ (logCube a=0 ↔ ∃ b, b^3=a) := by decide +kernel

theorem action {K : Type*} [Field K] [Algebra (ZMod 7) K] (r : K)
    (a : ZMod 7) (n : a ≠ 0) (e : r^3=algebraMap (ZMod 7) K a) :
    r^7=2^(logCube a).val*r := by
  have h := congrArg (algebraMap (ZMod 7) K) (frobenius a n).1
  rw [map_pow,map_pow,map_ofNat,← e] at h
  rw [← h]; ring

set_option maxHeartbeats 2000000 in
theorem normTable : ∀ a x y z : ZMod 7, logCube a ≠ 0 →
    Cyclic.norm a x y z=0 → x=0 ∧ y=0 ∧ z=0 := by decide +kernel

theorem unit {x : Z} (h : red x ≠ 0) : IsUnit x := by
  by_contra v; exact h (Ternary.mod_zero.mpr v)

theorem valuation {x : Z} (h : red x ≠ 0) : (x:Q).valuation=0 := by
  obtain ⟨a,e⟩ := (unit h).exists_right_inv
  have k := congrArg PadicInt.valuation e
  rw [PadicInt.valuation_mul (unit h).ne_zero (right_ne_zero_of_mul (e.trans_ne one_ne_zero)),
    PadicInt.valuation_one] at k
  rw [PadicInt.valuation_coe]
  omega

theorem normalize (x y z : Q) (n : ¬(x=0 ∧ y=0 ∧ z=0)) :
    ∃ (d : Q) (u v w : Z), d ≠ 0 ∧ (u:Q)=d*x ∧ (v:Q)=d*y ∧ (w:Q)=d*z ∧
      ¬ (red u=0 ∧ red v=0 ∧ red w=0) := by
  let f : Fin 3 → Q := ![x,y,z]
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f j‖) Finset.univ_nonempty
  have mx (j) : ‖f j‖ ≤ ‖f i‖ := h j (Finset.mem_univ j)
  have ne : f i ≠ 0 := by
    intro e
    have zero (j) : f j=0 := norm_eq_zero.mp
      (le_antisymm (by simpa [e] using mx j) (norm_nonneg _))
    exact n ⟨zero 0,zero 1,zero 2⟩
  let d := (f i)⁻¹
  have bound (j) : ‖d*f j‖ ≤ 1 := by
    rw [norm_mul,show d=(f i)⁻¹ from rfl,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ne),mul_one]
    exact mx j
  let v (j) : Z := ⟨d*f j,bound j⟩
  have e : v i=1 := Subtype.ext (inv_mul_cancel₀ ne)
  refine ⟨d,v 0,v 1,v 2,inv_ne_zero ne,rfl,rfl,rfl,?_⟩
  intro k
  have p : red (v i) ≠ 0 := by rw [e,map_one]; exact one_ne_zero
  fin_cases i <;> exact p (by tauto)

theorem normVal {a : Z} (h : logCube (red a) ≠ 0) (x y z : Q)
    (m : Cyclic.norm (a:Q) x y z ≠ 0) :
    (3:ℤ) ∣ (Cyclic.norm (a:Q) x y z).valuation := by
  obtain ⟨d,u,v,w,nd,f,g,k,n⟩ := normalize x y z (by
    rintro ⟨rfl,rfl,rfl⟩; simp [Cyclic.norm] at m)
  have e : red (Cyclic.norm a u v w) ≠ 0 := fun eq =>
    n (normTable _ _ _ _ h (by simpa [Cyclic.norm,map_ofNat] using eq))
  have r : ((Cyclic.norm a u v w:Z):Q) = d^3 * Cyclic.norm (a:Q) x y z := by
    unfold Cyclic.norm
    push_cast
    rw [f,g,k,show ((3:Z):Q)=3 from map_ofNat PadicInt.Coe.ringHom 3]
    ring
  have l := valuation e
  rw [r,Padic.valuation_mul (pow_ne_zero 3 nd) m,Padic.valuation_pow] at l
  exact ⟨-d.valuation,by push_cast at l; linarith⟩

def tame (a : Z) (b : Q) : ZMod 3 := (b.valuation:ZMod 3)*logCube (red a)

theorem vanishes {a : Z} {b : Q} (n : b ≠ 0)
    (e : ∃ x y z, b=Cyclic.norm (a:Q) x y z) : tame a b=0 := by
  obtain ⟨x,y,z,rfl⟩ := e
  unfold tame
  by_cases h : logCube (red a)=0
  · rw [h,mul_zero]
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by simpa using normVal h x y z n),zero_mul]
end Seven
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
