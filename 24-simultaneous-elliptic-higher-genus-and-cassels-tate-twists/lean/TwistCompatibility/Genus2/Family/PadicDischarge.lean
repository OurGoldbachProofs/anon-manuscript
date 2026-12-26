import TwistCompatibility.Genus2.Family.PadicGenerators

noncomputable section
namespace TwistCompatibility.Genus2.Family.PadicH
open Elliptic.Odd
open Elliptic.Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {h l x : ℚ_[p]} {A D : Bool → SC}

variable {L : Finset ℕ} {d : ℤ}

/-- Actual square classes of the five affine factors of the centered equation. -/
def model (p : ℕ) [Fact p.Prime] (L : Finset ℕ) (d : ℤ) :=
  image (height L : ℚ_[p]) ((2*d : ℤ) : ℚ_[p])

theorem lead_ne (hp : p ≠ 2) (hd : ¬p ∣ d.natAbs) : ((2*d : ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_mul]
  apply mul_ne_zero
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact fun h' => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  exact hd

theorem setup (H : Primes L) (hp : p ∈ L) (hd : ¬p ∣ d.natAbs) :
    Collision (height L : ℚ_[p]) ((2*d : ℤ) : ℚ_[p]) := by
  have h3 := (H p hp).2
  have ho : p ≠ 2 := by omega
  refine ⟨ho,?_,?_,?_,?_⟩
  · exact_mod_cast (height_gt H).ne'
  · rw [← Nat.cast_one (R := ℚ_[p]),← Nat.cast_sub (height_gt H).le]
    exact Padic.norm_natCast_lt_one_iff.mpr (collision H hp)
  · rw [← PadicInt.coe_intCast]
    exact unit_norm (by rw [map_intCast]; exact lead_ne ho hd)
  rw [mn,bit_one (by rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr h3)]

theorem int_sign (z : ℤ) (hz : (z : ZMod p) ≠ 0) :
    legendreSym p z = 1 ↔ (cl (z : ℚ_[p])).2 = 0 := by
  have hn : PadicInt.toZMod (z : ℤ_[p]) ≠ 0 := by rw [map_intCast]; exact hz
  rw [← PadicInt.coe_intCast,cl_unit hn,map_intCast,legendreSym.eq_one_iff p hz]
  simp [bit]

theorem sign_rule (H : Primes L) (hp : p ∈ L) (hd : ¬p ∣ d.natAbs) (i : Bool) :
    legendreSym p (exterior (height L) d i) = 1 ↔ t ((2*d : ℤ) : ℚ_[p]) i = 0 := by
  have B := setup H hp hd
  have hn := lead_ne B.odd hd
  rw [exterior_residue H hp,t,← cl_mul (nonzero_norm B.unit) (nonzero_norm (s_norm p i))]
  cases i
  · have hu : (↑(-(2*d : ℤ)) : ZMod p) ≠ 0 := by rw [Int.cast_neg]; exact neg_ne_zero.mpr hn
    simpa [s] using int_sign _ hu
  simpa [s] using int_sign _ hn

theorem rule_iff (H : Primes L) (hp : p ∈ L) (hd : ¬p ∣ d.natAbs) (z : Fiber 2) :
    z ∈ model p L d ↔ localRule p (height L) d (fun _ => depth (height L : ℚ_[p])) z := by
  have B := setup H hp hd
  let b := ((2*d : ℤ) : ℚ_[p])
  have hr : ∃ i, t b i = 0 := by
    by_cases hv : t b true = 0
    · exact ⟨true,hv⟩
    exact ⟨false,(opposite B true).trans (by rw [odd_bit hv,CharTwo.add_self_eq_zero])⟩
  obtain ⟨i,hi⟩ := hr
  have hj : t b (!i) ≠ 0 := by rw [opposite B,hi,add_zero]; exact one_ne_zero
  rw [model,exact_image B i hi,pair_rule,localRule,doubleRule]
  simp_rw [sign_rule H hp hd]
  simp [b] at hi hj
  cases i <;> simp only [Bool.not_false,Bool.not_true] at hj ⊢ <;>
    simp [Bool.forall_bool,hi,hj,and_comm]

theorem realized (H : Primes L) (hp : p ∈ L) (hd : ¬p ∣ d.natAbs) :
    realizes p (height L) d (model p L d) :=
  ⟨rfl,_,rule_iff H hp hd⟩

omit [Fact p.Prime] in
theorem odd_width (H : Primes L) (hp : p ∈ L) : width p = 2 := by
  have h3 := (H p hp).2
  simp [width,show p ≠ 0 by omega,show p ≠ 2 by omega]

/-- Replace precisely the untouched places. The other entries remain parameters. -/
def install (H : Primes L) (d : ℤ) (M : LocalData) : LocalData := fun p =>
  if hp : p ∈ L ∧ ¬p ∣ d.natAbs then
    letI : Fact p.Prime := ⟨(H p hp.1).1⟩
    (odd_width H hp.1).symm ▸ model p L d
  else M p

theorem transport {n : ℕ} (e : n = 2) (H : Primes L) (hp : p ∈ L) (hd : ¬p ∣ d.natAbs) :
    realizes p (height L) d (m := n) (e.symm ▸ model p L d) ∧
    Admissible (e.symm ▸ model p L d : Submodule 𝔽 (Fiber n)) := by
  subst n
  exact ⟨realized H hp hd,(one_surplus H hp d hd _ (rule_iff H hp hd)).1⟩

def locations (H : Primes L) (d : ℤ) (M : LocalData) :
    Locations H d (install H d M) (places L d) where
  place := id
  inj := Set.injOn_id _
  mem _ hp := Finset.mem_union_left _ (selected H hp)
  equations p hp hd := by
    let : Fact p.Prime := ⟨(H p hp).1⟩
    simp only [id_eq,install,dite_eq_left (And.intro hp hd)]
    exact (transport (odd_width H hp) H hp hd).1

theorem loss (H : Primes L) (hd : Squarefree d.natAbs) {j : ℕ}
    (hj : d.natAbs.primeFactors.card ≤ j) (M : LocalData)
    (ha : ∀ q ∈ places L d, ¬(q ∈ L ∧ ¬q ∣ d.natAbs) → Admissible (M q)) :
    L.card - j ≤ systemDimension (places L d) (install H d M) := by
  have h0 : 0 ∈ places L d := Finset.mem_union_left _ (old_zero _)
  have h2 : 2 ∈ places L d := Finset.mem_union_left _ (old_two _)
  apply finite_loss (loc := localization (places L d)) (locations H d M) hd hj
    (fixedGlobal _) (fixed_dimension _ h0 h2) _ (fun q _ => fixed_image _ q)
  intro q hq
  by_cases ht : q ∈ L ∧ ¬q ∣ d.natAbs
  · let : Fact q.Prime := ⟨(H q ht.1).1⟩
    rw [install,dite_eq_left ht]
    exact (transport (odd_width H ht.1) H ht.1 ht.2).2
  rw [install,dite_eq_right ht]
  exact ha q hq ht

end TwistCompatibility.Genus2.Family.PadicH
