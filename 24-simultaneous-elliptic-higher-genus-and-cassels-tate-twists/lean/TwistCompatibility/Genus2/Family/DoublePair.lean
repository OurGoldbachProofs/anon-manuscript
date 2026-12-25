import TwistCompatibility.Genus2.Family.Surplus

noncomputable section
namespace TwistCompatibility.Genus2.Family

open LinearMap Module Submodule

local notation "𝔹" => ZMod 2

theorem plane_coordinates (z : V) : z ∈ B ↔ z 1 = z 0 ∧ z 2 = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨h1,h2⟩
    refine ⟨![z 0,z 3],?_⟩
    ext i
    fin_cases i <;> simp [generators,h1,h2]

def unitSum (i : Bool) (u : V) : 𝔹 := if i then u 0 + u 1 + u 2 else u 0 + u 1

def branch (i : Bool) := generators (if i then ![0,1] else ![1,0])

theorem unitSum_pairing (i : Bool) (u : V) : unitSum i u = pairing (branch i) u := by
  cases i <;> simp [unitSum, pairing, branch, generators, dotProduct, binary, Fin.sum_univ_succ]
  all_goals grind

def coordinate (i : Bool) (v : V) : 𝔹 := if i then v 3 else v 0

/-- Index i is the split pair. Its valuation is arbitrary. For the other pair n is
the parity of the depth. Coordinates of a fiber are ordered by valuation, then unit. -/
def doubleRule (i : Bool) (n : 𝔹) (v : Fiber 2) :=
  v 0 ∈ B ∧ unitSum i (v 1) = 0 ∧ coordinate (!i) (v 0) = n * unitSum (!i) (v 1)

def assemble (i : Bool) (n : 𝔹) (x : V) : Fiber 2 :=
  ![generators (if i then ![n*x 3,x 2] else ![x 2,n*x 3]),
    ![x 0 + (if i then x 3 else 0), x 0, x 3, x 1]]

def params (i : Bool) (n : 𝔹) : V →ₗ[𝔹] Fiber 2 where
  toFun := assemble i n
  map_add' := by
    intro u v
    ext k j
    fin_cases k <;> fin_cases j <;> cases i <;> simp [assemble,generators,mul_add]
    abel
  map_smul' := by
    intro c u
    ext k j
    fin_cases k <;> fin_cases j <;> cases i <;> simp [assemble,generators,mul_add,mul_left_comm]

def recover (i : Bool) (v : Fiber 2) : V :=
  ![(v 1) 1, (v 1) 3, coordinate i (v 0), (v 1) 2]

theorem params_left (i : Bool) (n : 𝔹) : Function.LeftInverse (recover i) (params i n) := by
  intro x
  ext k
  fin_cases k <;> cases i <;> simp [recover,params,assemble,generators,coordinate]

def doublePair (i : Bool) (n : 𝔹) := LinearMap.range (params i n)

theorem pair_rule (i : Bool) (n : 𝔹) (x : Fiber 2) :
    x ∈ doublePair i n ↔ doubleRule i n x := by
  constructor
  · rintro ⟨v,rfl⟩
    cases i <;> simp [doubleRule, unitSum, coordinate, plane_coordinates,
      params,assemble,generators, CharTwo.add_self_eq_zero]
    grind
  · intro h
    refine ⟨recover i x, ?_⟩
    ext j k
    cases i <;> simp [doubleRule,unitSum,coordinate,plane_coordinates] at h <;>
      fin_cases j <;> fin_cases k <;> simp [recover,params,assemble,generators,coordinate] <;> grind

theorem doublePair_admissible (i : Bool) (n : 𝔹) : Admissible (doublePair i n) := by
  constructor
  · rw [doublePair, LinearMap.finrank_range_of_inj (params_left i n).injective]
    simp [V]
  · intro x hx
    have hr := (pair_rule i n x).mp hx
    have h0 : shift 2 x 0 = 0 := by
      rw [shift_apply, ← LinearMap.mem_ker, fixed]
      exact hr.1
    have h1 : shift 2 x 1 ∈ B := by
      rw [shift_apply, ← image]
      exact ⟨_,rfl⟩
    have hm : shift 2 x ∈ doublePair i n := by
      rw [pair_rule]
      have hy (j : Bool) : unitSum j (shift 2 x 1) = 0 := by
        rw [unitSum_pairing]
        exact totally_isotropic (x := branch j) (by exact ⟨_,rfl⟩) h1
      simp [doubleRule,h0,hy,coordinate]
    have he : conjugate 2 x = shift 2 x - x := by simp [shift]
    rw [he]
    exact Submodule.sub_mem _ hm hx

def residual : Fiber 2 →ₗ[𝔹] 𝔹 := (LinearMap.proj 2 : V →ₗ[𝔹] 𝔹).comp (LinearMap.proj 1 : Fiber 2 →ₗ[𝔹] V)

theorem doublePair_intersection (i : Bool) (n : 𝔹) :
    doublePair i n ⊓ plane 2 = doublePair i n ⊓ ker residual := by
  ext x
  simp only [Submodule.mem_inf, plane_iff, mem_ker]
  apply and_congr_right
  intro hx
  have h := (pair_rule i n x).mp hx
  change (∀ j, x j ∈ B) ↔ x 1 2 = 0
  constructor
  · intro hh
    exact ((plane_coordinates _).mp (hh 1)).2
  · intro hh j
    fin_cases j
    · exact h.1
    · change x 1 ∈ B
      refine (plane_coordinates _).mpr ⟨?_,hh⟩
      cases i <;> simp [doubleRule,unitSum,hh] at h <;> grind

theorem doublePair_surplus (i : Bool) (n : 𝔹) : surplus (doublePair i n) = 1 := by
  have hs : (doublePair i n).map residual = ⊤ := by
    apply top_unique
    intro c _
    exact ⟨params i n ![0,0,0,c], ⟨_,rfl⟩, rfl⟩
  have hr := restrictedRank residual (doublePair i n)
  rw [hs, finrank_top, Module.finrank_self, (doublePair_admissible i n).dim,
    ←doublePair_intersection, intersection_dimension (doublePair_admissible i n)] at hr
  omega

end TwistCompatibility.Genus2.Family
