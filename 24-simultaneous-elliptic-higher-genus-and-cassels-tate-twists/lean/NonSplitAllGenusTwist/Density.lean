import NonSplitAllGenusTwist.Transition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Evaluation
open Module LinearMap Finset
variable {ι J : Type}

/-- A joint evaluation space, with the classes indexed by ι.
Independence means that no scalar combination vanishes on every evaluation. -/
def Independent [Fintype ι] (W : Submodule F (ι → J → F)) :=
  ∀ c : ι → F, (∀ x ∈ W, ∀ j, ∑ i, c i * x i j = 0) → c = 0

def Stable (W : Submodule F (ι → J → F)) :=
  ∀ x ∈ W, ∀ e : (J → F) →ₗ[F] (J → F), (fun i => e (x i)) ∈ W

variable (W : Submodule F (ι → J → F))

theorem from_generators {B : Type} (ρ : B → ((J → F) →ₗ[F] (J → F)))
    (dense : Submodule.span F (Set.range ρ) = ⊤)
    (inv : ∀ b, ∀ x ∈ W, (fun i => ρ b (x i)) ∈ W) : Stable W := by
  intro x hx e
  have he : e ∈ Submodule.span F (Set.range ρ) := by rw [dense]; trivial
  induction he using Submodule.span_induction with
  | mem a h => obtain ⟨b,rfl⟩ := h; exact inv b x hx
  | zero => exact W.zero_mem
  | add _ _ _ _ ha hb => exact W.add_mem ha hb
  | smul c _ _ ha => exact W.smul_mem c ha

variable [Fintype ι] [Fintype J]

theorem density (ind : Independent W) (st : Stable W) : W = ⊤ := by
  classical
  by_contra ne
  obtain ⟨l,hl,le⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  have line (j : J) (a : ι → F) : l (fun i => Pi.single j (a i)) = 0 := by
    let c := fun i => l (Pi.single i (Pi.single j 1))
    have expand (b : ι → F) : l (fun i => Pi.single j (b i)) = ∑ i, c i * b i := by
      have e : (fun i => Pi.single j (b i) : ι → J → F) =
          ∑ i, b i • (Pi.single i (Pi.single j 1) : ι → J → F) := by
        ext i k
        simp [Pi.single_apply,ite_apply]
      rw [e,map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    have zero : c = 0 := by
      apply ind
      intro x hx k
      rw [← expand (fun i => x i k)]
      let e := (LinearMap.proj k : (J → F) →ₗ[F] F).smulRight (Pi.single j 1 : J → F)
      have he : (fun i => Pi.single j (x i k)) = fun i => e (x i) := by
        ext i t
        simp [e,Pi.single_apply]
      rw [he]
      exact mem_ker.mp (le (st x hx e))
    simp [expand,zero]
  apply hl
  apply LinearMap.ext
  intro y
  have ee : y = ∑ j, (fun i => Pi.single j (y i j)) := by
    ext i k
    simp [Pi.single_apply]
  rw [ee,map_sum]
  exact sum_eq_zero fun j _ => line j (fun i => y i j)

theorem split_step (ind : Independent W) (st : Stable W)
    (s w : ℕ) (t r : (ι → J → F) → ℕ)
    (pt : ∀ x ∈ W, PT.Law s (t x) w (r x))
    (target : ι → J → F) (hr : r target = w) : ∃ x ∈ W, t x + w = s := by
  have h : target ∈ W := by rw [density W ind st]; trivial
  have b := pt target h
  rw [hr] at b
  exact ⟨_,h,PT.full b⟩
end NonSplitAllGenusTwist.Evaluation
