import AlgebraicLifting.Uniqueness.UnitNormals
import Mathlib.Topology.Semicontinuity.Basic

/-! Compactness of the normalized support problem; continuity from above even for collapsed bodies. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
open Fan Uniqueness Supports
variable {n : ℕ} {ρ : Type} [Fintype ρ] {u : ρ → V n} {a h k : ρ → ℝ}

/-- Compact sections of a closed relation, projected along a fixed continuous map. -/
theorem projected_upper {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {m : ℕ} {K : Set Y} (hc : IsCompact K) {S : Set X}
    (A : X → Set Y) (hA : IsClosed {z : X × Y | z.2 ∈ A z.1})
    (hb : ∀ x ∈ S, A x ⊆ K) (g : Y → Fin m → ℝ) (hg : Continuous g) :
    UpperSemicontinuousOn (fun x => volume.real (g '' A x)) S := by
  intro x hx b h
  obtain ⟨U,hU,ho,hm⟩ := Set.exists_isOpen_lt_of_lt (g '' A x) (ENNReal.ofReal b)
    ((ENNReal.lt_ofReal_iff_toReal_lt
      (measure_ne_top_of_subset (Set.image_mono (hb x hx))
        ((hc.image hg).measure_ne_top (μ := volume)))).mpr h)
  have ht : ∀ᶠ t in 𝓝 x, ∀ y ∈ K, y ∈ A t → g y ∈ U := by
    refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : y ∈ A x
    · filter_upwards [(ho.preimage (hg.comp continuous_snd)).mem_nhds
        (show (x,y) ∈ (g ∘ Prod.snd) ⁻¹' U from hU ⟨y,hy,rfl⟩)] with z hz
      exact fun _ => hz
    filter_upwards [hA.isOpen_compl.mem_nhds
      (show (x,y) ∈ {z : X × Y | z.2 ∈ A z.1}ᶜ from hy)] with z hz
    exact fun e => (hz e).elim
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht' hts
  refine ENNReal.toReal_lt_of_lt_ofReal ((measure_mono ?_).trans_lt hm)
  rintro _ ⟨y,hy,rfl⟩
  exact ht' y (hb t hts hy) hy

abbrev normals (u : ρ → V n) : ρ → U n := fun i => dot (u i)

def cost (a h : ρ → ℝ) : ℝ := ∑ i, a i * h i

structure Data (u : ρ → V n) (a : ρ → ℝ) : Prop where
  unit : ∀ i, dot (u i) (u i) = 1
  distinct : Function.Injective u
  span : Submodule.span ℝ (Set.range u) = ⊤
  pos : ∀ i, 0 < a i
  balance : ∑ i, a i • u i = 0

theorem Data.ker (p : Data u a) : (LinearMap.pi (normals u)).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply dotProduct_eq_zero
  intro w
  have hw : w ∈ Submodule.span ℝ (Set.range u) := by rw [p.span]; trivial
  change dot x w = 0
  refine Submodule.span_induction (p := fun z _ => dot x z = 0) ?_ (map_zero _)
    (fun y z _ _ hy hz => by rw [map_add,hy,hz,add_zero])
    (fun r y _ hy => by rw [map_smul,hy,smul_zero]) hw
  rintro _ ⟨i,rfl⟩
  rw [dot_comm]
  exact congrFun hx i

theorem Data.nonempty (p : Data u a) : Nonempty ρ := by
  by_contra! hn
  have eq := LinearMap.ker_eq_bot.mp p.ker
  have H : (1 : V n) = 0 := eq (funext fun i => isEmptyElim i)
  exact one_ne_zero (congrFun H 0 : (1 : ℝ) = 0)

theorem Data.shift_cost (p : Data u a) (h : ρ → ℝ) (x : V n) :
    cost a (shift (normals u) h x) = cost a h := by
  have he : ∑ i, a i * normals u i x = 0 := by
    have hh := congrArg (dot x) p.balance
    rw [map_sum,map_zero] at hh
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hh
    rw [map_smul,dot_comm x (u i)]
    rfl
  simp only [cost,shift,mul_sub,sum_sub_distrib,he,sub_zero]

theorem Data.le_budget (p : Data u a) (hh : 0 ≤ h) (i : ρ) :
    h i ≤ cost a h / a i :=
  (le_div_iff₀' (p.pos i)).mpr
    (single_le_sum (f := fun j => a j * h j) (fun j _ => mul_nonneg (p.pos j).le (hh j))
      (mem_univ i))

theorem Data.compact (p : Data u a) (h : ρ → ℝ) :
    IsCompact (region (normals u) h) := by
  let F := LinearMap.pi (normals u)
  let k : ρ → ℝ := fun i => h i - cost a h / a i
  apply (isCompact_Icc.image F.leftInverse.continuous_of_finiteDimensional
    (s := Set.Icc k h)).of_isClosed_subset (region_closed _ _)
  intro x hx
  refine ⟨F x,⟨fun i => ?_,hx⟩,LinearMap.leftInverse_apply_of_inj p.ker x⟩
  have e := p.le_budget (h := shift (normals u) h x)
    (fun j => sub_nonneg.mpr (hx j)) i
  rw [p.shift_cost] at e
  exact sub_le_comm.mp e

def feasible (a : ρ → ℝ) := {h | 0 ≤ h ∧ cost a h = 1}

theorem Data.bound (p : Data u a) (hh : h ∈ feasible a) :
    h ∈ Set.Icc 0 (fun i => 1 / a i) := by
  refine ⟨hh.1,fun i => ?_⟩
  simpa only [hh.2] using p.le_budget hh.1 i

theorem Data.feasible_compact (p : Data u a) : IsCompact (feasible a) := by
  have hc : Continuous (cost a) := by unfold cost; fun_prop
  exact isCompact_Icc.of_isClosed_subset
    (isClosed_Ici.inter (isClosed_eq hc continuous_const)) (fun _ h' => p.bound h')

theorem Data.volume_upper (p : Data u a) :
    UpperSemicontinuousOn (fun h => volume.real (region (normals u) h)) (feasible a) := by
  have hc : IsClosed {z : (ρ → ℝ) × V n | z.2 ∈ region (normals u) z.1} := by
    change IsClosed {z : (ρ → ℝ) × V n | ∀ i, normals u i z.2 ≤ z.1 i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      ((normals u i).continuous_of_finiteDimensional.comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)
  simpa only [Set.image_id] using projected_upper (p.compact (fun i => 1 / a i))
    (region (normals u)) hc (S := feasible a)
    (fun _ hh _ hx i => (hx i).trans ((p.bound hh).2 i)) id continuous_id

end AlgebraicLifting.MinkowskiExist
