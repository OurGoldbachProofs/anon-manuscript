import AlgebraicLifting.LogConcave.Coercivity

/-! Propagation of the index along a support-number segment.
The facet forms control the increase on the old nonpositive hyperplane.
Continuous induction then replaces one fixed argument at a time. -/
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

variable [Fintype ρ]

def assemble (G : ρ → (ρ → ℝ) → (ρ → ℝ) → ℝ) (u x y : ρ → ℝ) :=
  ∑ i, u i * G i x y

variable {G : ρ → (ρ → ℝ) → (ρ → ℝ) → ℝ}
variable {v : ρ → ℝ}

theorem quad_assemble (G : ρ → (ρ → ℝ) → (ρ → ℝ) → ℝ) (u x y : ρ → ℝ) :
    quad (assemble G u) x y = ∑ i, u i * quad (G i) x y := by
  simp only [quad, assemble, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem control (a : PositiveForm C (assemble G u)) (h : IndexOne C (assemble G u))
    (c : Rays C) (ho : IsOpen C) (hu : u ∈ C) (hv : ∀ i, 0 < v i)
    (g : ∀ i, IndexOne C (G i)) (gp : ∀ i, 0 < G i u u)
    (hs : ∀ z ∈ C, ∀ x ∈ C, assemble G u z x = assemble G z u x) :
    ∃ K : ℝ, ∀ x ∈ C, ∀ y ∈ C, assemble G u u x = assemble G u u y →
      quad (assemble G v) x y ≤ K * (-quad (assemble G u) x y) := by
  choose k hk using coordinate_bound a h c hu ho (fun i => G i u) hs
  refine ⟨∑ i, v i * (k i / G i u u), ?_⟩
  intro x hx y hy he
  rw [quad_assemble G v, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (gp i)).mpr
    ((g i u hu x hx y hy).trans (hk i x hx y hy he))) (hv i).le

def blend (u v : ρ → ℝ) (t : ℝ) := (1-t) • u + t • v

theorem along_segment (G : ρ → (ρ → ℝ) → (ρ → ℝ) → ℝ) (u v x y : ρ → ℝ) (t : ℝ) :
    quad (assemble G (blend u v t)) x y =
      (1-t) * quad (assemble G u) x y + t * quad (assemble G v) x y := by
  simp only [quad_assemble, blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype ρ] in
theorem blend_compose (u v : ρ → ℝ) (s t : ℝ) :
    blend (blend u v s) v t = blend u v (s + t*(1-s)) := by
  funext i
  simp only [blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem index_closed (G : ρ → (ρ → ℝ) → (ρ → ℝ) → ℝ) (C : Set (ρ → ℝ))
    (u v : ρ → ℝ) : IsClosed {s : ℝ | IndexOne C (assemble G (blend u v s))} := by
  unfold IndexOne
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_iInter fun x =>
    isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  have hc (p q : ρ → ℝ) : Continuous (fun s => assemble G (blend u v s) p q) := by
    simp only [assemble, blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  unfold quad
  exact isClosed_le ((hc z z).mul (((hc x x).add (hc y y)).sub
    (continuous_const.mul (hc x y)))) (((hc z x).sub (hc z y)).pow 2)

variable {n : ℕ} {D : Chamber n ρ}

omit [Fintype ρ] in
theorem segment_mem (hu : u ∈ D.C) (hv : v ∈ D.C) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    blend u v t ∈ D.C := by
  rcases ht.eq_or_lt with h|h
  · simpa [blend, ← h] using hu
  exact D.add (D.scale hu (sub_pos.mpr ht')) (D.scale hv h)

theorem advance (hu : u ∈ D.C) (hv : v ∈ D.C)
    (a : ∀ w ∈ D.C, PositiveForm D.C (assemble G w))
    (g : ∀ i, IndexOne D.C (G i)) (gp : ∀ i, 0 < G i u u)
    (hs : ∀ z ∈ D.C, ∀ x ∈ D.C, assemble G u z x = assemble G z u x)
    (h : IndexOne D.C (assemble G u)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ IndexOne D.C (assemble G (blend u v t)) := by
  have c : Rays D.C := fun _ hx _ hz _ ht => D.add hx (D.scale hz ht)
  obtain ⟨K,hk⟩ := control (a _ hu) h c D.isOpen hu (D.pos hv) g gp hs
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * K < 1 - t := by
    exact (show Continuous (fun t : ℝ => t*K) by fun_prop).continuousWithinAt.tendsto.eventually_lt
      (show Continuous (fun t : ℝ => 1-t) by fun_prop).continuousWithinAt.tendsto (by simp)
  have band : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,ht',h₁⟩ := (small.and band).exists
  refine ⟨t, ht', h₁, change_reference (a _ hu) (a _ (segment_mem hu hv ht'.le h₁)) c hu ?_⟩
  intro x hx y hy he
  rw [along_segment]
  linarith only [mul_le_mul_of_nonneg_left (hk _ hx _ hy he) ht'.le,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) (on_kernel (a _ hu) h hu hx hy he)]

theorem propagate (hu : u ∈ D.C) (hv : v ∈ D.C)
    (a : ∀ w ∈ D.C, PositiveForm D.C (assemble G w))
    (g : ∀ i, IndexOne D.C (G i)) (gp : ∀ i, ∀ w ∈ D.C, 0 < G i w w)
    (hs : ∀ w ∈ D.C, ∀ z ∈ D.C, ∀ x ∈ D.C, assemble G w z x = assemble G z w x)
    (h : IndexOne D.C (assemble G u)) : IndexOne D.C (assemble G v) := by
  have h0 : IndexOne D.C (assemble G (blend u v 0)) := by simpa [blend] using h
  suffices IndexOne D.C (assemble G (blend u v 1)) by simpa [blend] using this
  refine ((index_closed G D.C u v).inter isClosed_Icc).mem_of_ge_of_forall_exists_gt
    h0 zero_le_one ?_
  rintro s ⟨hgood,hlo,hhi⟩
  have hw := segment_mem hu hv hlo hhi
  obtain ⟨t,ht,ht',he⟩ := advance hw hv a g (fun i => gp i _ hw) (hs _ hw) hgood
  rw [blend_compose] at he
  exact ⟨_, he, lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hhi)),
    by nlinarith only [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hhi)]⟩

end AlgebraicLifting.LogConcave
