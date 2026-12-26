import TwistCompatibility.Genus2.PadicGeneral.RamifiedH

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
open Family.PadicH (s total row)
variable {h : ℚ_[p]}

open Family
variable {L : Finset ℕ} {a : ℤ}

theorem lead_odd (hp : p ≠ 2) (ha : Squarefree a.natAbs) (hd : p ∣ a.natAbs) :
    ((2*a : ℤ) : ℚ_[p]) ≠ 0 ∧ (cl ((2*a : ℤ) : ℚ_[p])).1 = 1 := by
  obtain ⟨b,rfl⟩ := Int.natCast_dvd.mpr hd
  have hb : ¬p ∣ b.natAbs := by
    intro he
    rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
    exact (Fact.out : p.Prime).not_isUnit (ha p (mul_dvd_mul_left p he))
  have hu : ‖((2*b : ℤ) : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast]
    exact unit_norm (by rw [map_intCast]; exact PadicH.lead_ne hp hb)
  rw [show (2*((p : ℤ)*b)) = (p : ℤ)*(2*b) by ring,Int.cast_mul,Int.cast_natCast]
  exact ⟨mul_ne_zero prime_ne (nonzero_norm hu),by
    rw [cl_mul prime_ne (nonzero_norm hu),Prod.fst_add,cl_prime,parity_zero hu,add_zero]⟩

theorem separated_nat {n : ℕ} (hn : 1 < n) : Separated (n : ℚ_[p]) := by
  refine ⟨Nat.cast_ne_zero.mpr (by omega),?_,?_⟩
  · intro he
    have hz : ((n+1 : ℕ) : ℚ_[p]) = 0 := by rw [Nat.cast_add_one,he,neg_add_cancel]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) hz
  exact_mod_cast hn.ne'

theorem square_nat {n : ℕ} (hn : IsSquare n) : IsSquare (n : ℚ_[p]) := by
  obtain ⟨b,rfl⟩ := hn
  exact ⟨b,Nat.cast_mul b b⟩

theorem ramified_height (hp : p ≠ 2) {n : ℕ} (ht : 1 < n) (hs : IsSquare n)
    (ha : Squarefree a.natAbs) (hd : p ∣ a.natAbs) :
    Admissible (PadicH.image (n : ℚ_[p]) ((2*a : ℤ) : ℚ_[p])) ∧
    ∀ w, w ∈ PadicH.image (n : ℚ_[p]) ((2*a : ℤ) : ℚ_[p]) ↔
      w 1 = slope (centered (n : ℚ_[p])) ((2*a : ℤ) : ℚ_[p]) (deltaH (n : ℚ_[p])) *ᵥ w 0 := by
  have H := separated_nat (p := p) ht
  have sq := square_nat (p := p) hs
  have he : (cl (n : ℚ_[p])).1 = 0 := by rw [cl_square H.nz sq]; rfl
  obtain ⟨hn,hv⟩ := lead_odd hp ha hd
  exact ⟨ramified_admissible hp H he sq hn hv,ramified_image hp H he hn hv⟩

theorem curve_H (hp : p ≠ 2) (ha : Squarefree a.natAbs) (hd : p ∣ a.natAbs) :
    Admissible (PadicH.image (121 : ℚ_[p]) ((2*a : ℤ) : ℚ_[p])) := by
  simpa using (ramified_height hp (n := 121) (by decide) ⟨11,rfl⟩ ha hd).1

def Ramifies (p : ℕ) (a : ℤ) := p.Prime ∧ p ≠ 2 ∧ p ∣ a.natAbs

omit [Fact p.Prime] in
theorem ram_width (hr : Ramifies p a) : width p = 2 := by
  simp [width,hr.1.ne_zero,hr.2.1]

def fill (L : Finset ℕ) (a : ℤ) (M : LocalData) : LocalData := fun q =>
  if hr : Ramifies q a then
    letI : Fact q.Prime := ⟨hr.1⟩
    (ram_width hr).symm ▸ PadicH.model q L a
  else M q

theorem admissible_transport (H : Primes L) (hne : L.Nonempty) (ha : Squarefree a.natAbs)
    (hr : Ramifies p a) {n : ℕ} (e : n = 2) :
    Admissible (e.symm ▸ PadicH.model p L a : Submodule 𝔽 (Fiber n)) := by
  subst n
  exact (ramified_height hr.2.1 (height_gt H) (height_square H hne) ha hr.2.2).1

theorem loss_with_ramification (H : Primes L) (hne : L.Nonempty) (ha : Squarefree a.natAbs)
    {j : ℕ} (hj : a.natAbs.primeFactors.card ≤ j) (M : LocalData)
    (hm : ∀ q ∈ places L a, ¬(q ∈ L ∧ ¬q ∣ a.natAbs) → ¬Ramifies q a → Admissible (M q)) :
    L.card - j ≤ systemDimension (places L a) (PadicH.install H a (fill L a M)) := by
  apply PadicH.loss H ha hj
  intro q hq h
  by_cases hr : Ramifies q a
  · let : Fact q.Prime := ⟨hr.1⟩
    rw [fill,dite_eq_left hr]
    exact admissible_transport H hne ha hr (ram_width hr)
  rw [fill,dite_eq_right hr]
  exact hm q hq h hr

end TwistCompatibility.Genus2.PadicGeneral
