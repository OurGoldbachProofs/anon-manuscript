import TwistCompatibility.Genus2.PadicGeneral.GraphTest
import TwistCompatibility.Genus2.PadicGeneral.LaplacianTransfer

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

theorem full_iff (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) (Δ : Mat) :
    Endpoints r d u Δ ↔ valTransfer r d ^ 2 = 1 ∧ Δ = valTransfer r d := by
  rw [endpoints_iff hp hr hd hu hn]
  constructor
  · intro he
    have hs : valTransfer r d ^ 2 = 1 :=
      (transfer_isUnit r (cl d).1).mp (IsUnit.of_mul_eq_one _ he)
    refine ⟨hs,?_⟩
    rw [sq] at hs
    exact (IsUnit.of_mul_eq_one _ he).mul_left_cancel (he.trans hs.symm)
  rintro ⟨he,rfl⟩
  exact (sq _).symm.trans he

def formOf (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) := J * (1 + valTransfer r d)

/-- Input is the valuation table alone. -/
def tag (M : Mat) : ℕ :=
  if M.rank = 0 then 0 else if M.rank = 1 then 1 else if decide (∀ i, M i i = 0) then 6 else 7

theorem correct_tag {i : ℕ} {M : Mat} (hi : i ∈ nilReps)
    (he : Congruent (form i) M) : tag M = i := by
  have hb := Local.Orbit.reps_bounded _ (Local.Orbit.nil_mem.mp hi).1
  have hs := he.invariant (Local.Orbit.form_symm _ hb)
  rw [Local.Orbit.profile_eq hb] at hs
  have h1 : M.rank = (Local.Orbit.profile i).1 := (congrArg Prod.fst hs).symm
  have h2 : decide (∀ j, M j j = 0) = (Local.Orbit.profile i).2.2 :=
    (congrArg (fun x : ℕ × ℕ × Bool => x.2.2) hs).symm
  rw [tag,h1,h2]
  simp only [Local.Orbit.nilReps,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> decide +kernel

theorem tag_sound (hs : valTransfer r d ^ 2 = 1) :
    tag (formOf r d) ∈ nilReps ∧ Congruent (form (tag (formOf r d))) (formOf r d) := by
  have h : (1 + valTransfer r d)^2 = 0 := by
    rw [sq] at hs
    rw [sq,mul_add,mul_one,add_mul,one_mul,hs,add_comm (valTransfer r d),
      CharTwo.add_self_eq_zero]
  obtain ⟨i,⟨hi,he⟩,_⟩ := Local.Orbit.classify_nil (val_symm r d) h
  rw [correct_tag hi (show Congruent (form i) (formOf r d) from he)]
  exact ⟨hi,he⟩

theorem classify (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) {i : ℕ} (hi : i ∈ nilReps) :
    (∃ Δ, Endpoints r d u Δ ∧ Congruent (form i) (J * (1 + Δ))) ↔
      valTransfer r d ^ 2 = 1 ∧ tag (formOf r d) = i := by
  simp_rw [full_iff hp hr hd hu hn]
  constructor
  · rintro ⟨_,⟨hs,rfl⟩,he⟩
    exact ⟨hs,correct_tag hi he⟩
  rintro ⟨hs,rfl⟩
  exact ⟨_,⟨hs,rfl⟩,(tag_sound hs).2⟩

end TwistCompatibility.Genus2.PadicGeneral
