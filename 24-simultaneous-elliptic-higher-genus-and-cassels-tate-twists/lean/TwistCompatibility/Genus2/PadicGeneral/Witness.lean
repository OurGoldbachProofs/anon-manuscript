import TwistCompatibility.Genus2.PadicGeneral.GraphTest

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix hiding J
open Local.Orbit (Congruent form nilReps tally)

def embedRoots (p : ℕ) [Fact p.Prime] (a : Fin 5 → ℤ) : Fin 5 → ℚ_[p] := fun i => a i

def edgeBit (p : ℕ) (a : Fin 5 → ℤ) : Edges := fun i j =>
  if (p : ℤ) ∣ a i - a j ∧ ¬ (p : ℤ)^2 ∣ a i - a j then 1 else 0

theorem short_depth {x : ℤ} (h : ¬ (p : ℤ)^3 ∣ x) :
    padicValInt p x = if (p : ℤ) ∣ x then if (p : ℤ)^2 ∣ x then 2 else 1 else 0 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hx : x ≠ 0 := fun he => h (by rw [he]; exact dvd_zero _)
  split
  · rename_i hd
    split
    · rename_i hw
      obtain ⟨b,rfl⟩ := hw
      have hb : ¬ (p : ℤ) ∣ b := fun t => h (by rw [pow_succ]; exact mul_dvd_mul_left _ t)
      rw [padicValInt.mul (pow_ne_zero 2 hp) (right_ne_zero_of_mul hx), sq,
        padicValInt.mul hp hp,padicValInt.self (Fact.out : p.Prime).one_lt,
        padicValInt.eq_zero_of_not_dvd hb]
    rename_i hw
    obtain ⟨b,rfl⟩ := hd
    have hb : ¬ (p : ℤ) ∣ b := fun t => hw (by rw [sq]; exact mul_dvd_mul_left _ t)
    rw [padicValInt.mul hp (right_ne_zero_of_mul hx),padicValInt.self (Fact.out : p.Prime).one_lt,
      padicValInt.eq_zero_of_not_dvd hb]
  exact padicValInt.eq_zero_of_not_dvd ‹_›

theorem depth_table (a : Fin 5 → ℤ) (h : ∀ i j, i ≠ j → ¬ (p : ℤ)^3 ∣ a i - a j) :
    Function.Injective (embedRoots p a) ∧ depths (embedRoots p a) = edgeBit p a := by
  constructor
  · intro i j he
    by_contra hn
    have hh : a i = a j := Int.cast_injective (α := ℚ_[p]) he
    exact h i j hn (by rw [hh,sub_self]; exact dvd_zero _)
  funext i j
  by_cases he : i = j
  · subst j
    simp [depths,edgeBit,cl_zero]
  rw [depths,embedRoots,embedRoots,← Int.cast_sub,cl,Padic.valuation_intCast,short_depth (h i j he),edgeBit]
  split_ifs <;> first | rfl | tauto

def examples : Fin 4 → Fin 5 → ℤ :=
  ![![0,1,2,3,4],![0,5,1,2,3],![0,25,5,30,1],![0,5,1,6,2]]

def addresses : Fin 4 → ℕ := ![0,19,108,915]

def labels : Fin 4 → ℕ := ![0,1,6,7]

theorem fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] fivePrime

def curve (k : Fin 4) := embedRoots 5 (examples k)

def change (k : Fin 4) : Mat := transfer 1 (edgeBit 5 (examples k))

theorem checked_roots (k : Fin 4) : Function.Injective (curve k) ∧
    valTransfer (curve k) (5 : ℚ_[5]) = change k := by
  have hs : ∀ k i j, i ≠ j → ¬(5 : ℤ)^3 ∣ examples k i - examples k j := by decide +kernel
  obtain ⟨hi,hh⟩ := depth_table (p := 5) (examples k) (hs k)
  refine ⟨hi,?_⟩
  have hv : cl (5 : ℚ_[5]) = (1,0) := cl_prime (p := 5)
  rw [valTransfer,curve,hv,hh]
  rfl

theorem checked_form (k : Fin 4) : J * (1 + change k) = form (addresses k) := by
  ext i j
  simp only [change,transfer,Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,Matrix.add_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem cert_orbit (k : Fin 4) : Congruent (form (labels k)) (J * (1 + change k)) := by
  rw [checked_form]
  fin_cases k
  · exact .refl _
  all_goals exact Local.Orbit.same_profile (by decide) (by decide) (by decide +kernel)

theorem checked_inverse (k : Fin 4) : change k * change k = 1 := by
  have hl : labels k ∈ nilReps := by revert k; decide +kernel
  have hh := (Local.Orbit.square_zero_iff (1 + change k)).mpr
    ((cert_orbit k).sandwich_iff.mp (Local.Orbit.nil_mem.mp hl).2)
  rw [sq,mul_add,mul_one,add_mul,one_mul,← add_assoc,add_assoc 1,
    CharTwo.add_self_eq_zero,add_zero,CharTwo.add_eq_zero] at hh
  exact hh.symm

theorem actual_endpoints (k : Fin 4) {u : ℚ_[5]} (hu : cl u = (0,1)) (hn : u ≠ 0) :
    Endpoints (curve k) 5 u (change k) ∧
    Congruent (form (labels k)) (J * (1 + change k)) := by
  obtain ⟨hi,hv⟩ := checked_roots k
  exact ⟨(endpoints_iff (by decide) hi (by norm_num) hu hn _).mpr
    (by rw [hv,checked_inverse]),cert_orbit k⟩

theorem orbit_six {ω : GaloisField 2 2} (hw : ω^2 = 1 + ω) :
    (∃ u : ℚ_[5], cl u = (0,1) ∧ Endpoints (curve 2) 5 u (change 2)) ∧
    Congruent (form 6) (J * (1 + change 2)) ∧
    tally ω (J * (1 + change 2)) = (320,192) ∧
    160 < (tally ω (J * (1 + change 2))).2 := by
  obtain ⟨u,hn,hu⟩ := all_classes (p := 5) (by decide) (0,1)
  have he : Congruent (form 6) (J * (1 + change 2)) := cert_orbit 2
  have ht := (he.tally_eq ω).symm.trans (Local.Orbit.tally_6 hw)
  exact ⟨⟨u,hu,(actual_endpoints 2 hu hn).1⟩,he,ht,by rw [ht]; decide⟩

end TwistCompatibility.Genus2.PadicGeneral
