import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyPadicUnits
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCasselsPadicPoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


open Eisen

abbrev FamilyPoint (L : List ℕ) (p : ℕ) [Fact p.Prime] :=
  LocalPoint p 1 ((L.prod:ℤ)^2) (rad L) (fourth L)

abbrev FamilyAdeles (L : List ℕ) := ∀ p : ℕ, [Fact p.Prime] → FamilyPoint L p

variable {L : List ℕ} {p : ℕ} [Fact p.Prime]

theorem local_family_exists (h : Places L) (hk : ¬3 ∣ L.length) :
    Nonempty (FamilyAdeles L) := by
  have all (q : ℕ) [Fact q.Prime] : Nonempty (FamilyPoint L q) := by
    apply LocalPoint.of_soluble
    rw [Int.cast_one,Int.cast_natCast]
    exact adjusted hk (family_padic h q)
  exact ⟨fun q _ => Classical.choice (all q)⟩

theorem residue_of_approx (x : ℤ_[p]) : (approx 3 x : ZMod p) = PadicInt.toZMod x := by
  have h : (approx 3 x : ℤ_[p]) - x ∈ RingHom.ker (PadicInt.toZModPow 3) := by
    rw [RingHom.mem_ker, map_sub, map_intCast, approx_cast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  have hd := map_dvd PadicInt.toZMod h
  rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (by decide : 3 ≠ 0), zero_dvd_iff,
    map_sub, map_intCast, sub_eq_zero] at hd
  exact hd

/-- Evaluation in the residue field with a specified image of the cube root of unity. -/
def residueValue {K : Type*} [CommRing K] (ω : K) (κ : ZMod p →+* K)
    (P : FamilyPoint L p) : K :=
  (L.prod:K)^2 * κ (PadicInt.toZMod P.y)^3 -
  ω * ((fourth L:K)*κ (PadicInt.toZMod P.t)^3) -
  (2+ω) * (2*(L.prod:K)) * κ (PadicInt.toZMod P.y) *
    κ (PadicInt.toZMod P.z) * κ (PadicInt.toZMod P.t)

def representative (P : FamilyPoint L p) : E :=
  value L.prod (fourth L) (2*L.prod) (approx 3 P.y) (approx 3 P.z) (approx 3 P.t)

theorem representative_eq {K : Type*} [CommRing K] (ρ : E →+* K) (κ : ZMod p →+* K)
    (P : FamilyPoint L p) : ρ (representative P) = residueValue (ρ w) κ P := by
  simp only [representative, value, residual, mixed, residueValue, map_sub, map_pow,
    map_intCast, map_mul, map_add, map_ofNat, map_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
    ← residue_of_approx]

theorem family_at_two (h : Places L) (hk : ¬3 ∣ L.length) (P : FamilyPoint L 2) :
    residueValue (reduce w) (algebraMap (ZMod 2) Four) P = 1 := by
  rw [← representative_eq]
  have hu : (2:ℤ) ∣ fourth L := by
    rcases fourth_cases hk with ⟨_,hu⟩|⟨_,hu⟩
    · rw [hu]
      decide
    rw [hu]
  apply value_two hu (dvd_mul_right _ _)
  exact leading_two h hk (by simpa only [Nat.cast_ofNat] using P.primitive (n := 3) (by decide))
    (by simpa only [Nat.cast_ofNat, one_mul] using P.congruence 3)

def splitResidue (ρ : E →+* ZMod p) (P : FamilyPoint L p) : ZMod p :=
  residueValue (ρ w) (RingHom.id _) P

theorem fourth_cube (h : Places L) (hk : ¬3 ∣ L.length) (hp : p ∈ L) :
    ∃ s : ZMod p, s ≠ 0 ∧ s^3 = (fourth L:ZMod p) := by
  obtain ⟨_,hp9,b,hb⟩ := h p hp
  have hb' : (b:ZMod p)^3 = 2 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hb, Nat.cast_ofNat]
  have hb0 : (b:ZMod p) ≠ 0 := by
    intro e
    have hn := prime_unit Nat.prime_two (by omega : p ≠ 2)
    rw [e, zero_pow (by decide : 3 ≠ 0)] at hb'
    exact hn (by simpa using hb'.symm)
  rcases fourth_cases hk with ⟨_,hu⟩|⟨_,hu⟩
  · refine ⟨b^2,pow_ne_zero _ hb0,?_⟩
    rw [← pow_mul, mul_comm 2 3, pow_mul, hb', hu]
    norm_num
  exact ⟨b,hb0,by rw [hb',hu,Int.cast_ofNat]⟩

theorem family_at_split (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (ρ : E →+* ZMod p) (P : FamilyPoint L p) :
    ∃ s : ZMod p, s ≠ 0 ∧ splitResidue ρ P = -ρ w * s^3 := by
  obtain ⟨s,hs,hs3⟩ := fourth_cube h hk hp
  have ht : ¬(p:ℤ) ∣ approx 3 P.t :=
    leading_split h hn hp (P.primitive (n := 3) (by decide))
      (by simpa only [one_mul] using P.congruence 3)
  have ht' : (approx 3 P.t:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
  obtain ⟨m,hm,_⟩ := list_split h hn hp
  have hM : ((L.prod:ℤ):ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m,hm⟩
  refine ⟨s * (approx 3 P.t:ZMod p),mul_ne_zero hs ht',?_⟩
  rw [splitResidue, ← representative_eq, mul_pow, hs3]
  simp only [representative, value, residual, mixed, map_sub, map_mul, map_pow, map_intCast,
    Int.cast_mul, hM, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_sub,
    sub_zero, neg_mul, mul_assoc]

theorem family_symbol (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (hp : p ∈ L) (ρ : E →+* ZMod p) (P : FamilyPoint L p) :
    splitResidue ρ P ≠ 0 ∧ splitResidue ρ P ^ ((p-1)/3) = ρ w := by
  obtain ⟨s,hs,hf⟩ := family_at_split h hn hk hp ρ P
  have h9 := (h p hp).2.1
  rw [hf, show -ρ w * s^3 = ρ w * (-s)^3 by ring]
  refine ⟨mul_ne_zero ((root_prim (by omega : p ≠ 3) ρ).ne_zero (by decide))
    (pow_ne_zero _ (neg_ne_zero.mpr hs)),?_⟩
  rw [mul_pow, modPower h9 (neg_ne_zero.mpr hs), mul_one,
    show (p-1)/3 = 3*((p-1)/9)+1 by omega, pow_succ, pow_mul, ← map_pow, w_cube,
    map_one, one_pow, one_mul]

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
