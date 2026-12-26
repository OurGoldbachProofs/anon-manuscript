import AlgebraicLifting.LogConcave.Chamber

/-! On an open cone we may test the index using differences. This does not
require an extension of the bodies to negative support parameters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Filter Topology Finset
open scoped Pointwise
variable {ρ : Type} {C : Set (ρ → ℝ)}
variable {A B : (ρ → ℝ) → (ρ → ℝ) → ℝ}
variable {x y u z : ρ → ℝ}


def quad {α : Type} (M : α → α → ℝ) (x y : α) := M x x + M y y - 2*M x y

def IndexOne {α : Type} (S : Set α) (M : α → α → ℝ) : Prop :=
  ∀ u ∈ S, ∀ x ∈ S, ∀ y ∈ S, M u u * quad M x y ≤ (M u x - M u y)^2

structure PositiveForm (C : Set (ρ → ℝ)) (A : (ρ → ℝ) → (ρ → ℝ) → ℝ) : Prop where
  sym : ∀ x y, A x y = A y x
  pos : ∀ x ∈ C, ∀ y ∈ C, 0 < A x y
  ray : ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ C, ∀ t : ℝ, 0 < t →
    A (x + t • u) y = A x y + t * A u y

def Rays (C : Set (ρ → ℝ)) : Prop :=
  ∀ x ∈ C, ∀ z ∈ C, ∀ s : ℝ, 0 < s → x + s • z ∈ C

theorem quad_flip (a : PositiveForm C A) (x y : ρ → ℝ) : quad A y x = quad A x y := by
  rw [quad, quad, a.sym y x, add_comm]

theorem quad_ray (a : PositiveForm C A) (c : Rays C) (hx : x ∈ C) (hy : y ∈ C)
    (hu : u ∈ C) {t : ℝ} (ht : 0 < t) :
    quad A (x + t • u) y = quad A x y + 2*t*(A u x - A u y) + t^2*A u u := by
  have hv := c _ hx _ hu _ ht
  rw [quad, quad, a.ray _ hx _ hv _ hu _ ht, a.ray _ hx _ hy _ hu _ ht,
    a.sym x (x + t • u), a.sym u (x + t • u), a.ray _ hx _ hx _ hu _ ht,
    a.ray _ hx _ hu _ hu _ ht, a.sym x u]
  ring

theorem realize (a : PositiveForm C A) (b : PositiveForm C B) (c : Rays C)
    (hx : x ∈ C) (hy : y ∈ C) (hu : u ∈ C) (hz : z ∈ C) (t : ℝ) :
    ∃ v ∈ C, ∃ w ∈ C,
      quad B v w = quad B x y + 2*t*(B z x - B z y) + t^2*B z z ∧
      A u v - A u w = A u x - A u y + t*A u z := by
  rcases lt_trichotomy 0 t with ht|rfl|ht
  · refine ⟨_, c _ hx _ hz t ht, y, hy, quad_ray b c hx hy hz ht, ?_⟩
    rw [a.sym u (x + t • z), a.ray _ hx _ hu _ hz _ ht, a.sym x u, a.sym z u]
    ring
  · exact ⟨x,hx,y,hy,by simp,by simp⟩
  refine ⟨x,hx,_,c _ hy _ hz (-t) (neg_pos.mpr ht),?_,?_⟩
  · rw [quad_flip b, quad_ray b c hy hx hz (neg_pos.mpr ht), quad_flip b x y]
    ring
  rw [a.sym u (y + -t • z), a.ray _ hy _ hu _ hz _ (neg_pos.mpr ht), a.sym y u, a.sym z u]
  ring

/-- A nonpositive hyperplane leaves at most one positive direction. -/
theorem change_reference (a : PositiveForm C A) (b : PositiveForm C B)
    (c : Rays C) (hu : u ∈ C)
    (h : ∀ x ∈ C, ∀ y ∈ C, A u x = A u y → quad B x y ≤ 0) :
    IndexOne C B := by
  intro z hz x hx y hy
  let t := (A u y - A u x) / A u z
  obtain ⟨v,hv,w,hw,he,hd⟩ := realize a b c hx hy hu hz t
  have hvw : A u v = A u w := by
    rw [show t * A u z = A u y - A u x from div_mul_cancel₀ _ (a.pos _ hu _ hz).ne'] at hd
    linarith only [hd]
  have hn := h v hv w hw hvw
  rw [he] at hn
  linarith only [mul_nonpos_of_nonneg_of_nonpos (b.pos _ hz _ hz).le hn,
    sq_nonneg (B z x - B z y + t * B z z)]

end AlgebraicLifting.LogConcave
