import CentralSimpleAlgebrasAndCubics.FamilyRamifiedNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cubic


open Eisen

variable {L : List ℕ} {p : ℕ} [Fact p.Prime]

theorem ramified_lift {r : ZMod p} (hp : p ≠ 3) (hr : IsPrimitiveRoot r 3) :
    ∃ ω : ℤ_[p], PadicInt.toZMod ω = r ∧ IsPrimitiveRoot (ω:ℚ_[p]) 3 := by
  let s : ℤ_[p] := r.val
  let f : Polynomial ℤ_[p] := Polynomial.X^3 - 1
  have hd : Polynomial.aeval s (Polynomial.derivative f) = 3*s^2 := by
    simp [f, Polynomial.derivative_pow]
  have hf (u : ℤ_[p]) : Polynomial.aeval u f = u^3-1 := by simp [f]
  have hs : PadicInt.toZMod s = r := by simp [s]
  have hu : IsUnit (3*s^2) := by
    by_contra h
    have h3 : (3 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_three hp
    exact mul_ne_zero h3 (pow_ne_zero 2 (hr.ne_zero (by decide)))
      (by simpa [hs,map_ofNat] using mod_zero.mpr h)
  have H : ‖Polynomial.aeval s f‖ < ‖Polynomial.aeval s (Polynomial.derivative f)‖^2 := by
    rw [hf,hd,PadicInt.isUnit_iff.mp hu,one_pow,← PadicInt.not_isUnit_iff,← mod_zero]
    rw [map_sub,map_pow,hs,hr.pow_eq_one,map_one,sub_self]
  obtain ⟨ω,hω,hc,_⟩ := hensels_lemma H
  rw [hf,sub_eq_zero] at hω
  rw [hd,PadicInt.isUnit_iff.mp hu,← PadicInt.not_isUnit_iff,← mod_zero,map_sub,
    sub_eq_zero,hs] at hc
  refine ⟨ω,hc,IsPrimitiveRoot.mk_of_lt _ (by decide) ?_ ?_⟩
  · rw [← PadicInt.coe_pow,hω,PadicInt.coe_one]
  intro i hi hi' he
  have e : ω^i = 1 := PadicInt.coe_inj.mp (by rw [PadicInt.coe_pow,PadicInt.coe_one,he])
  have h : 3 ∣ i := hr.dvd_of_pow_eq_one i (by rw [← hc,← map_pow,e,map_one])
  omega

/-- Value of the cubic on the branch specified by a lifted root of unity. -/
def ramifiedValue (ω : ℤ_[p]) (P : FamilyPoint L p) : ℤ_[p] :=
  (L.prod:ℤ_[p])^2 * P.y^3 - ω * ((fourth L:ℤ_[p])*P.t^3) -
    (2+ω) * (2*(L.prod:ℤ_[p])) * P.y * P.z * P.t

theorem ramified_residue (ρ : E →+* ZMod p) {ω : ℤ_[p]} (hω : PadicInt.toZMod ω = ρ w)
    (P : FamilyPoint L p) :
    PadicInt.toZMod (ramifiedValue ω P) = splitResidue ρ P := by
  simp only [ramifiedValue,splitResidue,residueValue,hω,map_ofNat,map_intCast,map_natCast,
    map_mul,map_add,map_sub,map_pow,RingHom.id_apply]

theorem ramified_noncube (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (ρ : E →+* ZMod p) {ω : ℤ_[p]} (hω : PadicInt.toZMod ω = ρ w)
    (P : FamilyPoint L p) : ∀ c : ZMod p, c^3 ≠ PadicInt.toZMod (ramifiedValue ω P) := by
  rw [ramified_residue ρ hω]
  obtain ⟨hv,he⟩ := family_symbol h hn hk hp ρ P
  intro c hc
  have hc' : c ≠ 0 := fun e => hv (by rw [← hc,e,zero_pow (by decide : 3 ≠ 0)])
  have h9 := (h p hp).2.1
  apply (root_prim (by omega : p ≠ 3) ρ).ne_one (by decide)
  rw [← he,← hc,modPower h9 hc']

/-- At each split prime the specialization is nonsplit on either branch,
for every primitive integral point and every lift of the indicated root. -/
theorem family_nonsplit (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (ρ : E →+* ZMod p) {ω : ℤ_[p]} (hω : PadicInt.toZMod ω = ρ w)
    (hw : IsPrimitiveRoot (ω:ℚ_[p]) 3) (P : FamilyPoint L p) :
    ¬ Nonempty (Cyclic.Symbol (rad L:ℚ_[p]) (ramifiedValue ω P) ω ≃ₐ[ℚ_[p]] Cyclic.Mat ℚ_[p]) := by
  obtain ⟨m,em,hm⟩ := rad_simple h hn hp
  have hne : PadicInt.toZMod (m:ℤ_[p]) ≠ 0 := by
    rw [map_intCast]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have eq : (rad L:ℚ_[p]) = p*((m:ℤ_[p]):ℚ_[p]) := by
    rw [PadicInt.coe_intCast]
    exact_mod_cast em
  rw [eq]
  exact ramified_nonsplit hne (ramified_noncube h hn hk hp ρ hω P) hw

theorem family_nonsplit_branches (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (ρ : E →+* ZMod p) :
    ∃ ω : ℤ_[p], PadicInt.toZMod ω = ρ w ∧ IsPrimitiveRoot (ω:ℚ_[p]) 3 ∧
      ∀ P : FamilyPoint L p,
        ¬ Nonempty (Cyclic.Symbol (rad L:ℚ_[p]) (ramifiedValue ω P) ω ≃ₐ[ℚ_[p]] Cyclic.Mat ℚ_[p]) := by
  have h9 := (h p hp).2.1
  have hp3 : p ≠ 3 := by omega
  obtain ⟨ω,hω,hw⟩ := ramified_lift hp3 (root_prim hp3 ρ)
  exact ⟨ω,hω,hw,family_nonsplit h hn hk hp ρ hω hw⟩

end Cubic
end CentralSimpleAlgebrasAndCubics
end
