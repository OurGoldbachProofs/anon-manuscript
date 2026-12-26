import NonSplitAllGenusTwist.Density
import NonSplitAllGenusTwist.Elliptic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Governing
open Module LinearMap
variable {G B V : Type} [Group G] [Group B] [AddCommGroup V] [Module F V]

/-- At an arbitrary width, it suffices to prescribe a spanning array on
the quotient by (Frobenius - 1). The array may have a nonzero offset. -/
theorem prescribed_drop {ι J : Type} [Fintype ι] [Fintype J]
    (π : G →* B) (onto : Function.Surjective π) (b : B)
    (ρ : B →* (V ≃ₗ[F] V)) (z : ι → G → V) (hz : ∀ i, Cross π ρ (z i))
    (proj : V →ₗ[F] (J → F)) (W : Submodule F (ι → J → F))
    (realize : ∀ v ∈ W, ∃ n, π n = 1 ∧ ∀ i, proj (z i n) = v i)
    (ind : Evaluation.Independent W) (st : Evaluation.Stable W)
    (s : ℕ) (t r : G → ℕ) (pt : ∀ x, π x = b → PT.Law s (t x) (Fintype.card J) (r x))
    (bound : ∀ x, π x = b →
      finrank F (Submodule.span F (Set.range (fun i => proj (z i x)))) ≤ r x)
    (target : ι → J → F) (spans : Submodule.span F (Set.range target) = ⊤) :
    ∃ x, π x = b ∧ t x + Fintype.card J = s := by
  obtain ⟨g,rfl⟩ := onto b
  obtain ⟨n,hn,he⟩ := realize (fun i => target i - proj (z i g))
    (by rw [Evaluation.density W ind st]; trivial)
  have h : π (n*g) = π g := by rw [map_mul,hn,one_mul]
  have e : (fun i => proj (z i (n*g))) = target := by
    funext i
    rw [on_kernel π ρ _ (hz i) n g hn,map_add,he,sub_add_cancel]
  have low := bound _ h
  rw [e,spans,finrank_top,finrank_pi] at low
  have H := pt _ h
  have up := (PT.bounds H).1
  rw [le_antisymm up low] at H
  exact ⟨_,h,PT.full H⟩

/-- Vanishing lifts through a central extension when there are no invariants. -/
theorem central_vanishing (π : G →* B) (onto : Function.Surjective π)
    (ρ : B →* (V ≃ₗ[F] V))
    (fix : ∀ v, (∀ b, ρ b v = v) → v = 0)
    (comm : ∀ n, π n = 1 → ∀ x, x*n = n*x)
    (hv : Vanishes ρ) : Vanishes (ρ.comp π) := by
  intro z hz
  by_contra hf
  obtain ⟨n,hn,ne⟩ := detects π ρ z onto hz hv hf
  exact ne (central ρ π z hz onto fix comm n hn)

variable {A : Type}

/-- Finite sequences of twists. Each step can use its own prime set. -/
def Route (edge : A → A → Prop) : ℕ → A → A → Prop
  | 0, a, b => a = b
  | n+1, a, b => ∃ c, edge a c ∧ Route edge n c b

theorem descent (edge : A → A → Prop) (s : A → ℕ) (w : ℕ)
    (drop : ∀ a, w ≤ s a → ∃ b, edge a b ∧ s b + w = s a)
    (a : A) (k r : ℕ) (h : s a = k*w+r) :
    ∃ b, Route edge k a b ∧ s b = r := by
  induction k generalizing a with
  | zero => exact ⟨a,rfl,by simpa using h⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨b,hb,he⟩ := drop a (by omega)
    obtain ⟨d,hd,hr⟩ := ih b (by omega)
    exact ⟨d,⟨b,hb,hd⟩,hr⟩

theorem elliptic_route (edge : A → A → Prop) (s : A → ℕ)
    (drop : ∀ a, 2 ≤ s a → ∃ b, edge a b ∧ s b + 2 = s a) (a : A) :
    ∃ b, Route edge (s a / 2) a b ∧ s b = s a % 2 :=
  descent edge s 2 drop a _ _ (by omega)
end NonSplitAllGenusTwist.Governing
