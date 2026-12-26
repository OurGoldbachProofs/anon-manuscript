import TwistCompatibility.Genus2.PadicGeneral.Transfer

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

def valTransfer (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) := transfer (cl d).1 (depths r)

def unitTransfer (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) := transfer (cl d).2 (signs r)

/-- Both point spans have full valuation projection and the unit twist changes
their linear graph by Δ. -/
def Endpoints (r : Fin 5 → ℚ_[p]) (d u : ℚ_[p]) (Δ : Mat) : Prop :=
  ∃ A : Mat, (∀ s, s ∈ space r d ↔ s 1 = A *ᵥ s 0) ∧
    (∀ s, s ∈ space r (d*u) ↔ s 1 = (A+Δ) *ᵥ s 0)

theorem root_graph (hr : Function.Injective r) (hd : d ≠ 0) {A : Mat}
    (hg : ∀ s, s ∈ space r d ↔ s 1 = A *ᵥ s 0) :
    unitTransfer r d = A * valTransfer r d := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec]
  have hm := root_combination hr hd (J *ᵥ v)
  rw [hg] at hm
  simp only [mulVec_mulVec] at hm
  exact hm

theorem endpoints_iff (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) (Δ : Mat) :
    Endpoints r d u Δ ↔ valTransfer r d * Δ = 1 := by
  constructor
  · rintro ⟨A,h,k⟩
    have he := root_graph hr (mul_ne_zero hd hn) k
    have hx : unitTransfer r (d*u) = unitTransfer r d + 1 := by
      simp only [unitTransfer,transfer,cl_mul hd hn,hu,Prod.snd_add,unit_shift,add_mul,J_sq]
    have hy : valTransfer r (d*u) = valTransfer r d := by simp [valTransfer,cl_mul hd hn,hu]
    rw [hx,hy,add_mul,← root_graph hr hd h] at he
    exact mul_eq_one_comm.mp (add_left_cancel he.symm)
  intro he
  exact ⟨slope r d Δ,exact_graph hp hr hd he,flip_graph hp hr hd hu hn he⟩

theorem val_symm (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) :
    (J * (1 + valTransfer r d)).IsSymm := by
  have hs : (columns (cl d).1 (depths r)).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    by_cases h : i = j
    · subst j; rfl
    simp only [columns,of_apply,ite_eq_right h,ite_eq_right (Ne.symm h),depths]
    exact congrArg ((cl d).1 + ·) (parity_same (norm_sub_rev _ _))
  unfold valTransfer transfer
  change (J * (1 + columns _ _ * J))ᵀ = _
  rw [transpose_mul,transpose_add,transpose_one,transpose_mul,hs.eq,Local.Orbit.J_symm.eq]
  simp only [mul_add,add_mul,one_mul,mul_one,Matrix.mul_assoc]

theorem pairwise_unique {M : Mat} {a b : ℕ} (ha : a ∈ nilReps) (hb : b ∈ nilReps)
    (he : Congruent (form a) M) (hf : Congruent (form b) M) : a = b :=
  Local.Orbit.separate (Local.Orbit.nil_mem.mp ha).1 (Local.Orbit.nil_mem.mp hb).1
    (he.trans hf.symm)

theorem zero_diagonal (T : Mat) (hs : (J * (1 + T)).IsSymm)
    (ht : T * T = 1) : Congruent (form 6) (J * (1 + T)) ↔
      T ≠ 1 ∧ ∀ i, (J * (1 + T)) i i = 0 := by
  have hn : (1 + T)^2 = 0 := by
    rw [sq,mul_add,mul_one,add_mul,one_mul,ht,add_comm T,CharTwo.add_self_eq_zero]
  have he : 1 + T ≠ 0 ↔ T ≠ 1 := by rw [Ne,CharTwo.add_eq_zero,eq_comm]
  constructor
  · intro h
    refine ⟨he.mp ?_, (Local.Orbit.diagonal_iff (by decide : 6 ∈ [1,6,7]) h).mpr rfl⟩
    intro hz
    rw [hz,mul_zero] at h
    exact absurd (pairwise_unique (by decide : 6 ∈ nilReps) (by decide : 0 ∈ nilReps) h
      (by rw [Local.Orbit.form_zero]; exact .refl _)) (by decide)
  rintro ⟨hk,hdiag⟩
  obtain ⟨a,⟨ha,h⟩,_⟩ := Local.Orbit.classify_nonzero hs hn (he.mpr hk)
  rwa [← (Local.Orbit.diagonal_iff ha h).mp hdiag]

end TwistCompatibility.Genus2.PadicGeneral
