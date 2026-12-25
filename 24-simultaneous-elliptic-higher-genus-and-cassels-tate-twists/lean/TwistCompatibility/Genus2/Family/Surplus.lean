import TwistCompatibility.Genus2.Family.Branch

noncomputable section
namespace TwistCompatibility.Genus2.Family

open LinearMap Module Submodule

local notation "𝔹" => ZMod 2

/-- One copy of the branch module per basis vector of the local square classes. -/
abbrev Fiber (d : ℕ) := Fin d → V

def conjugate (d : ℕ) : Fiber d →ₗ[𝔹] Fiber d where
  toFun x i := τ (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

def shift (d : ℕ) : Fiber d →ₗ[𝔹] Fiber d := LinearMap.id + conjugate d

def plane (d : ℕ) : Submodule 𝔹 (Fiber d) := ker (shift d)

theorem shift_apply {d : ℕ} (x : Fiber d) (i : Fin d) : shift d x i = N (x i) := rfl

theorem plane_iff {d : ℕ} {x : Fiber d} : x ∈ plane d ↔ ∀ i, x i ∈ B := by
  rw [plane,mem_ker,funext_iff]
  simp only [shift_apply, ← fixed,mem_ker,Pi.zero_apply]

theorem plane_range (d : ℕ) : LinearMap.range (shift d) = plane d := by
  ext x
  rw [plane_iff]
  simp_rw [← image]
  constructor
  · rintro ⟨v,rfl⟩ i
    exact ⟨v i,rfl⟩
  · intro h
    choose v hv using h
    exact ⟨v, funext hv⟩

theorem plane_dimension (d : ℕ) : finrank 𝔹 (plane d) = 2*d := by
  have h := (shift d).finrank_range_add_finrank_ker
  rw [plane_range] at h
  change finrank 𝔹 (plane d) + finrank 𝔹 (plane d) = finrank 𝔹 (Fiber d) at h
  have he : finrank 𝔹 (Fiber d) = d*4 := by rw [Module.finrank_pi_fintype]; simp [V]
  rw [he] at h
  omega

variable {d : ℕ}

/-- Stability and the expected local dimension are all the surplus estimate needs. -/
structure Admissible (L : Submodule 𝔹 (Fiber d)) : Prop where
  dim : finrank 𝔹 L = 2*d
  stable : ∀ x ∈ L, conjugate d x ∈ L

def surplus (L : Submodule 𝔹 (Fiber d)) := finrank 𝔹 (L ⊓ plane d : Submodule 𝔹 (Fiber d)) - d

theorem intersection_dimension {L : Submodule 𝔹 (Fiber d)} (h : Admissible L) :
    finrank 𝔹 (L ⊓ plane d : Submodule 𝔹 (Fiber d)) = d + surplus L := by
  have hm : L.map (shift d) ≤ L ⊓ plane d := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨L.add_mem hx (h.stable x hx), ?_⟩
    rw [← plane_range]
    exact ⟨x,rfl⟩
  have hf := finrank_mono hm
  have hr := restrictedRank (shift d) L
  rw [h.dim] at hr
  change finrank 𝔹 (L.map (shift d)) +
    finrank 𝔹 (L ⊓ plane d : Submodule 𝔹 (Fiber d)) = 2*d at hr
  unfold surplus
  omega

theorem loss {L : Submodule 𝔹 (Fiber d)} (h : Admissible L) :
    finrank 𝔹 ((plane d).map L.mkQ) + surplus L = d := by
  have hr := quotientRank (plane d) L
  rw [inf_comm, intersection_dimension h, plane_dimension] at hr
  omega

variable {U ι : Type} [AddCommGroup U] [Module 𝔹 U] [FiniteDimensional 𝔹 U]

theorem restrict_one (f : U →ₗ[𝔹] Fiber d) {L : Submodule 𝔹 (Fiber d)} (h : Admissible L)
    {X : Submodule 𝔹 U} (hx : X.map f ≤ plane d) :
    finrank 𝔹 X + surplus L ≤ finrank 𝔹 (X ⊓ L.comap f : Submodule 𝔹 U) + d := by
  have hr := restrictedRank (L.mkQ.comp f) X
  rw [Submodule.map_comp, LinearMap.ker_comp, Submodule.ker_mkQ] at hr
  have hm := finrank_mono (Submodule.map_mono (f := L.mkQ) hx)
  have he := loss h
  omega

variable {k : ι → ℕ} (loc : ∀ i, U →ₗ[𝔹] Fiber (k i)) (L : ∀ i, Submodule 𝔹 (Fiber (k i)))

/-- Localized classes satisfying all the indicated local conditions. -/
def Sel (S : Finset ι) := S.inf fun i => (L i).comap (loc i)

omit [FiniteDimensional 𝔹 U] in
theorem sel_iff {S : Finset ι} {x : U} : x ∈ Sel loc L S ↔ ∀ i ∈ S, loc i x ∈ L i := by
  simp only [Sel, Finset.inf_eq_iInf, Submodule.mem_iInf, Submodule.mem_comap]

theorem surplus_count (S : Finset ι) (X : Submodule 𝔹 U)
    (h : ∀ i ∈ S, Admissible (L i)) (hx : ∀ i ∈ S, X.map (loc i) ≤ plane (k i)) :
    finrank 𝔹 X + ∑ i ∈ S, surplus (L i) ≤
      finrank 𝔹 (X ⊓ Sel loc L S : Submodule 𝔹 U) + ∑ i ∈ S, k i := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Sel,Finset.inf_empty,inf_top_eq]; simp
  | @insert i S hi ih =>
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    have ht := restrict_one (loc i) (h i (Finset.mem_insert_self _ _)) (X := X ⊓ Sel loc L S)
      ((Submodule.map_mono inf_le_left).trans (hx i (Finset.mem_insert_self _ _)))
    have he : Sel loc L (insert i S) = Sel loc L S ⊓ (L i).comap (loc i) := by
      rw [Sel,Finset.inf_insert,inf_comm,Sel]
    rw [he, ←inf_assoc, Finset.sum_insert hi, Finset.sum_insert hi]
    omega

theorem global_surplus (S : Finset ι) (X : Submodule 𝔹 U)
    (dim : finrank 𝔹 X = ∑ i ∈ S, k i)
    (h : ∀ i ∈ S, Admissible (L i)) (hx : ∀ i ∈ S, X.map (loc i) ≤ plane (k i)) :
    ∑ i ∈ S, surplus (L i) ≤ finrank 𝔹 (Sel loc L S ⊓ X : Submodule 𝔹 U) := by
  have ht := surplus_count loc L S X h hx
  rw [inf_comm]
  omega

end TwistCompatibility.Genus2.Family
