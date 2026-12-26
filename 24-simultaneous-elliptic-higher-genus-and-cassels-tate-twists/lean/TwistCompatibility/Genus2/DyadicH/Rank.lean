import TwistCompatibility.Genus2.DyadicH.Orthogonal

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
local notation "𝔽" => ZMod 2
variable {r : Fin 5 → ℚ_[2]} {d x y : ℚ_[2]} {z : Fin 5 → Cl2}
open Module

def form : LinearMap.BilinForm 𝔽 Five where
  toFun a :=
    { toFun := pairing a
      map_add' := by intros; rw [comm,add_pair,comm _ a,comm _ a]
      map_smul' := by
        intro c b
        rcases (show ∀ t : 𝔽, t = 0 ∨ t = 1 by decide +kernel) c with rfl|rfl
        · simp [pairing,hilbert2]
        rw [one_smul,RingHom.id_apply,one_smul] }
  map_add' a b := by
    apply LinearMap.ext
    intro w
    exact add_pair a b w
  map_smul' c a := by
    apply LinearMap.ext
    intro w
    change pairing (c • a) w = c • pairing a w
    rcases (show ∀ t : 𝔽, t = 0 ∨ t = 1 by decide +kernel) c with rfl|rfl
    · simp [pairing,hilbert2]
    rw [one_smul,one_smul]

theorem perfect : LinearMap.ker form = ⊥ := by
  apply le_bot_iff.mp
  intro a ha
  rw [LinearMap.mem_ker] at ha
  change a = 0
  funext i
  have hb (b : Cl2) : hilbert2 (a i) b = 0 := by
    have he := DFunLike.congr_fun ha (fun j => if i = j then b else 0)
    change pairing a (fun j => if i = j then b else 0) = 0 at he
    have hz (z : Cl2) : hilbert2 z 0 = 0 := by simp [hilbert2]
    simpa [pairing,apply_ite (hilbert2 _),hz] using he

  exact (by decide +kernel : ∀ x : Cl2, (∀ b, hilbert2 x b = 0) → x = 0) _ hb

def constants : Submodule 𝔽 Five := LinearMap.range (LinearMap.const (R := 𝔽))

theorem constants_rank : finrank 𝔽 constants = 3 := by
  have hi : Function.Injective (LinearMap.const : Cl2 →ₗ[𝔽] Five) := fun _ _ h => congrFun h 0
  rw [constants,LinearMap.finrank_range_of_inj hi]
  simp [Module.finrank_prod]

theorem disjoint_constants (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) :
    (image r d ⊓ constants) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨hx,a,rfl⟩
  have hz : ∑ _ : Fin 5, a = 0 := trace_zero hx
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,twice] at hz
  rw [hz,map_zero]
  exact Submodule.zero_mem _


/-- In five coordinates this cuts out the annihilator inside the norm kernel. -/
def polar (L : Submodule 𝔽 Five) := form.orthogonal (L ⊔ constants)

theorem annihilator (hr : Function.Injective r) (hd : d ≠ 0) :
    image r d ≤ polar (image r d) := by
  intro z hz
  rw [polar,LinearMap.BilinForm.mem_orthogonal_iff]
  intro w hw
  obtain ⟨u,hu,_,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  change pairing (u + (fun _ => a)) z = 0
  rw [add_pair,image_orthogonal hr hd hu hz,zero_add,comm]
  exact sym_zero (trace_zero hz) a

theorem sum_dimensions (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) :
    finrank 𝔽 (image r d) + finrank 𝔽 (polar (image r d)) = 12 := by
  have he := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := form) (image r d ⊔ constants)
  have hg := Submodule.finrank_sup_add_finrank_inf_eq (image r d) constants
  rw [disjoint_constants,constants_rank,finrank_bot,add_zero] at hg
  have hf : finrank 𝔽 Five = 15 := by simp [Five,Module.finrank_pi_fintype,Module.finrank_prod]
  rw [perfect,inf_bot_eq,finrank_bot,hf,hg] at he
  unfold polar
  omega

theorem rank_at_most_six (hr : Function.Injective r) (hd : d ≠ 0) :
    finrank 𝔽 (image r d) ≤ 6 := by
  have he := sum_dimensions r d
  have hl := Submodule.finrank_mono (annihilator hr hd)
  exact (show ∀ a b : ℕ, a+b = 12 → a ≤ b → a ≤ 6 by omega) _ _ he hl

theorem lagrangian_iff (hr : Function.Injective r) (hd : d ≠ 0) :
    image r d = polar (image r d) ↔ finrank 𝔽 (image r d) = 6 := by
  have he := sum_dimensions r d
  constructor
  · intro h
    rw [← h] at he
    exact (show ∀ a : ℕ, a+a = 12 → a = 6 by omega) _ he
  intro h
  exact Submodule.eq_of_le_of_finrank_eq (annihilator hr hd)
    ((show ∀ a b : ℕ, a+b = 12 → a = 6 → a = b by omega) _ _ he h)

/-- In the order of the three bits in the dyadic localization matrix. -/
def project : Five →ₗ[𝔽] Family.Fiber 3 where
  toFun u := ![fun i => (u i.castSucc).2.1, fun i => (u i.castSucc).2.2, fun i => (u i.castSucc).1]
  map_add' a b := by ext j i; fin_cases j <;> rfl
  map_smul' c a := by ext j i; fin_cases j <;> rfl

def space (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) := (image r d).map project

theorem fifth (hz : ∑ i, z i = 0) : z 4 = z 0 + z 1 + z 2 + z 3 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hz
  rw [add_assoc,add_assoc,eq_comm,← CharTwo.add_eq_zero,add_assoc,add_assoc,add_assoc]
  exact hz

theorem project_injective {u : Five} (hz : ∑ i, z i = 0) (hu : ∑ i, u i = 0)
    (he : project z = project u) : z = u := by
  have h (i : Fin 4) : z i.castSucc = u i.castSucc :=
    Prod.ext (congrFun (congrFun he 2) i)
      (Prod.ext (congrFun (congrFun he 0) i) (congrFun (congrFun he 1) i))
  funext i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  change z 4 = u 4
  have h0 : z 0 = u 0 := h 0
  have h1 : z 1 = u 1 := h 1
  have h2 : z 2 = u 2 := h 2
  have h3 : z 3 = u 3 := h 3
  rw [fifth hz,fifth hu,h0,h1,h2,h3]


theorem projection_dimension (r : Fin 5 → ℚ_[2]) (d : ℚ_[2]) :
    finrank 𝔽 (space r d) = finrank 𝔽 (image r d) := by
  unfold space
  have ht := restrictedRank project (image r d)
  have hi : image r d ⊓ LinearMap.ker project = ⊥ := by
    apply le_bot_iff.mp
    intro u hu
    have he := LinearMap.mem_ker.mp hu.2
    exact project_injective (trace_zero hu.1) (show ∑ i, (0 : Five) i = 0 by simp)
      (by rw [he,map_zero])
  rwa [hi,finrank_bot,add_zero] at ht

end TwistCompatibility.Genus2.DyadicH
