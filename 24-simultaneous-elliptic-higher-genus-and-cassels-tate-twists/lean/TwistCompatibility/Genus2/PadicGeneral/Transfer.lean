import TwistCompatibility.Genus2.PadicGeneral.Projection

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

abbrev Edges := Fin 5 → Fin 5 → 𝔽

def depths (r : Fin 5 → ℚ_[p]) : Edges := fun i j => (cl (r i - r j)).1

def signs (r : Fin 5 → ℚ_[p]) : Edges := fun i j => (cl (r i - r j)).2

/-- Columns for the finite branch points minus infinity, omitting the fifth.
The fifth row is recovered by taking the sum. -/
def columns (t : 𝔽) (g : Edges) : Mat := Matrix.of fun i j =>
  if i = j then ∑ k, g j.castSucc k else t + g j.castSucc i.castSucc

def transfer (t : 𝔽) (g : Edges) : Mat := columns t g * J

theorem cl_zero (p : ℕ) [Fact p.Prime] : cl (0 : ℚ_[p]) = 0 := by
  have h : angular (0 : ℚ_[p]) = 0 := by
    apply Subtype.ext
    change (0 : ℚ_[p]) / _ = 0
    exact zero_div _
  simp [cl,h,bit]

theorem self_entry (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (i : Fin 5) :
    kummer r d (r i) i = ∑ j, cl (r i - r j) := by
  rw [kummer,ite_eq_left rfl,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
    show 5-1 = 4 by decide,show 4 • cl d = 0 by
      rw [show 4 = 2+2 by rfl,add_smul,two_smul,twice],
    zero_add,← Finset.add_sum_erase Finset.univ (fun j => cl (r i - r j)) (Finset.mem_univ i),
    sub_self,cl_zero,zero_add]

theorem root_column (hr : Function.Injective r) (d : ℚ_[p]) (j : Fin 4) :
    project (kummer r d (r j.castSucc)) =
      ![fun i => columns (cl d).1 (depths r) i j,fun i => columns (cl d).2 (signs r) i j] := by
  ext a i
  by_cases h : i = j
  · subst i
    fin_cases a <;> simp [project,self_entry,columns,depths,signs,Prod.fst_sum,Prod.snd_sum]
  have ht : r j.castSucc ≠ r i.castSucc := hr.ne (Fin.castSucc_injective _ |>.ne (Ne.symm h))
  fin_cases a <;> simp [project,kummer,ht,columns,h,depths,signs]

theorem root_combination (hr : Function.Injective r) (hd : d ≠ 0) (v : V) :
    ![columns (cl d).1 (depths r) *ᵥ v,columns (cl d).2 (signs r) *ᵥ v] ∈ space r d := by
  have hm (i : Fin 4) : project (kummer r d (r i.castSucc)) ∈ space r d :=
    ⟨_,root_mem hr hd i.castSucc,rfl⟩
  have he : (∑ i : Fin 4, v i • project (kummer r d (r i.castSucc))) =
      ![columns (cl d).1 (depths r) *ᵥ v,columns (cl d).2 (signs r) *ᵥ v] := by
    simp_rw [root_column hr]
    ext a i
    fin_cases a <;> simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)

def slope (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (Δ : Mat) :=
  transfer (cl d).2 (signs r) * Δ

theorem exact_graph (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) {Δ : Mat}
    (he : transfer (cl d).1 (depths r) * Δ = 1) (s : Fiber 2) :
    s ∈ space r d ↔ s 1 = slope r d Δ *ᵥ s 0 := by
  apply graph_iff hp hr hd (fun v => slope r d Δ *ᵥ v)
  intro v
  have hm := root_combination hr hd ((J * Δ) *ᵥ v)
  unfold transfer at he
  simp only [mulVec_mulVec,← Matrix.mul_assoc,he,Matrix.one_mulVec] at hm
  exact hm

theorem unit_shift (t : 𝔽) (g : Edges) :
    columns (t+1) g = columns t g + J := by
  have hj : ∀ i j, J i j = if i = j then 0 else 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  ext i j
  simp only [columns,of_apply,Matrix.add_apply,hj]
  split <;> simp [add_right_comm]

theorem flip_graph (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {u : ℚ_[p]} (hu : cl u = (0,1)) (hn : u ≠ 0) {Δ : Mat}
    (he : transfer (cl d).1 (depths r) * Δ = 1) (s : Fiber 2) :
    s ∈ space r (d*u) ↔ s 1 = (slope r d Δ + Δ) *ᵥ s 0 := by
  rw [exact_graph hp hr (mul_ne_zero hd hn) (Δ := Δ) (by simpa [cl_mul hd hn,hu] using he)]
  simp only [slope,transfer,cl_mul hd hn,hu,Prod.snd_add,unit_shift,add_mul,J_sq,one_mul]

theorem graph_dimension (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {Δ : Mat} (he : transfer (cl d).1 (depths r) * Δ = 1) :
    Module.finrank 𝔽 (space r d) = 4 := by
  let f : V →ₗ[𝔽] Fiber 2 :=
    { toFun := fun v => ![v,slope r d Δ *ᵥ v]
      map_add' := by intros; ext i j; fin_cases i <;> simp [mulVec_add]
      map_smul' := by intros; ext i j; fin_cases i <;> simp [mulVec_smul] }
  have hi : Function.Injective f := fun _ _ h => congrFun h 0
  have heq : space r d = LinearMap.range f := by
    ext s
    rw [exact_graph hp hr hd he]
    constructor
    · intro h
      refine ⟨s 0,?_⟩
      funext i
      fin_cases i
      · rfl
      exact h.symm
    rintro ⟨v,rfl⟩
    rfl
  rw [heq,LinearMap.finrank_range_of_inj hi]
  simp [V]

end TwistCompatibility.Genus2.PadicGeneral
