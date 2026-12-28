module
public import QuarticDelPezzoAndKummerBrauerManin.QdpIsometry
public import QuarticDelPezzoAndKummerBrauerManin.QdpPotential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G)

/-- Inhomogeneous crossed homomorphisms written in faithful Cartan coordinates. -/
structure PicCycle (u : G → Pic) : Prop where
  deg : ∀ g h, degree (u (g*h)) = degree (u g) + degree (u h)
  comp : ∀ g h i, weight (u (g*h)) (A.p g i) =
    weight (u g) (A.p g i) + A.s g i * weight (u h) i

def readCycle (u : G → Pic) : Chain G := fun g i => rul (u g) (A.p g i)

theorem deg_zero [Fintype G] {u : G → Pic} (h : PicCycle A u) (g : G) :
    degree (u g) = 0 := by
  have e : (∑ k, degree (u (g*k))) = ∑ k, degree (u k) :=
    Equiv.sum_comp (Equiv.mulLeft g) (fun k => degree (u k))
  simp only [h.deg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_eq_right] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

theorem read_cocycle [Fintype G] {u : G → Pic} (h : PicCycle A u) :
    Cocycle A (readCycle A u) := by
  constructor
  · intro g k i
    have e := h.comp g k (A.p k i)
    simp only [weight, deg_zero A h, sub_zero] at e
    simp only [readCycle, A.perm]
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination e
  · intro g
    rw [show readCycle A u g = fun i => rul (u g) (A.p g i) from rfl, Equiv.sum_comp]
    exact (root_vectors _).mp ⟨_, deg_zero A h g,rfl⟩

theorem realize_cocycle {z : Chain G} (h : Cocycle A z) :
    ∃ u, PicCycle A u ∧ readCycle A u = z := by
  have ex (g : G) : ∃ x, degree x = 0 ∧ rul x = fun i => z g ((A.p g).symm i) := by
    apply (root_vectors _).mpr
    rw [Equiv.sum_comp]; exact h.root g
  choose u d r using ex
  refine ⟨u,⟨by intros; simp [d],?_⟩,?_⟩
  · intro g k i
    obtain ⟨j,rfl⟩ := (A.p k).surjective i
    simp only [weight,r,d,sub_zero, ← A.perm, Equiv.symm_apply_apply,h.comp]
    simp only [A.perm,Equiv.symm_apply_apply]
    ring
  · funext g i
    simp [readCycle,r]

theorem pic_boundary (z : cycles A) : z ∈ boundaries A ↔ ∃ x : Pic,
    ∀ g i, 2*z.val g i = weight x (A.p g i) - A.s g i * weight x i := by
  constructor
  · rintro ⟨w,hw,hh⟩
    obtain ⟨x,rfl⟩ := weight_surj w hw
    exact ⟨x,fun g i => by rw [hh g i]; ring⟩
  · rintro ⟨x,hx⟩
    exact ⟨weight x,weight_parity x,fun g i => by rw [hx]; ring⟩

end Qdp
