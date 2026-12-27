import GaloisEmbeddingAndMassey.MasseyIndependence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Cohomology Finset

variable {n : ℕ} {G R : Type*} [TopologicalSpace G] [CommRing R]

open Dwyer
open scoped Topology

def matrixAt (A : Array1 G R n) (g : G) : U R n :=
  ⟨Matrix.of (fun i j => if i < j then A i j g else if i = j then 1 else 0),by
    intro i j h
    change j < i at h
    simp [h.not_gt,h.ne'],by intro i; simp⟩

/-- Coordinatewise continuity suffices, since there are only finitely many coordinates. -/
def assemble (A : Array1 G R n) : Family G R n :=
  ⟨matrixAt A, by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have h : ∀ᶠ x in 𝓝 g, ∀ i j, A i j x = A i j g :=
      Filter.eventually_all.mpr fun i =>
        Filter.eventually_all.mpr fun j => (A i j).isLocallyConstant.eventually_eq g
    refine h.mono fun x hx => Subtype.ext ?_
    ext i j
    simp [matrixAt,hx]⟩

theorem assemble_entry (A : Array1 G R n) {i j : Idx n} (h : i < j) :
    entry (assemble A) i j = A i j := by
  apply LocallyConstant.ext
  intro g
  change (matrixAt A g).val i j = A i j g
  simp [matrixAt,h]

theorem assemble_val (A : Array1 G R n) (i j : Idx n) :
    chord (assemble A) i j = value univ A i j := by
  rw [← array_value]
  apply sum_congr rfl
  intro k hk
  obtain ⟨_,ik,kj⟩ := inside hk
  rw [assemble_entry _ ik,assemble_entry _ kj]

theorem unpack (A : Family G R n) : assemble (entry A) = A := by
  apply LocallyConstant.ext
  intro g
  apply Subtype.ext
  ext i j
  change (matrixAt (entry A) g).val i j = (A g).val i j
  rcases lt_trichotomy i j with e|rfl|e
  · simp only [matrixAt,Matrix.of_apply,ite_eq_left e]
    rfl
  · rw [diagonal,diagonal]
  · rw [lower _ e,lower _ e]

variable [Finite R] [Group G] [ContinuousMul G]

theorem assemble_valid {A : Array1 G R n} (ha : Proper univ 0 (last n) A) :
    Valid (assemble A) := by
  apply (coordinates _).mpr
  intro i j h p
  rw [assemble_entry _ h,assemble_val]
  exact ha i j ⟨mem_univ _,mem_univ _,Fin.zero_le _,h,Fin.le_last _⟩ p

/-- Recover the map to the central quotient from the cochain equations. -/
noncomputable def barMap {A : Array1 G R n} (ha : Proper univ 0 (last n) A) :
    G →* Bar R n :=
  MonoidHom.mk' (fun g => proj (assemble A g)) (by
    intro g h
    rw [← map_mul,assemble_valid ha g h])

omit [Group G] [ContinuousMul G] in
theorem proj_entry_eq {A B : Family G R n} (e : ∀ g, proj (A g) = proj (B g))
    (i j : Idx n) (p : ¬(i = 0 ∧ j = last n)) : entry A i j = entry B i j := by
  apply LocallyConstant.ext
  intro g
  change (A g).val i j = (B g).val i j
  rw [unique_translate (e g),z_left,Matrix.add_apply,Matrix.single_apply,
    ite_eq_right (fun h => p ⟨h.1.symm,h.2.symm⟩),add_zero]

theorem recover_entries {A : Array1 G R n} (ha : Proper univ 0 (last n) A) :
    ∃ h : IsLocallyConstant (barMap ha),
      ∀ i j, i < j → ¬(i = 0 ∧ j = last n) → entry (defining (barMap ha) h) i j = A i j := by
  refine ⟨(assemble A).isLocallyConstant.comp proj,?_⟩
  intro i j ij p
  exact (proj_entry_eq (B := assemble A) (fun g => proj_sec (barMap ha g)) i j p).trans
    (assemble_entry A ij)

theorem barMap_inverse (ρ : G →* Bar R n) (h : IsLocallyConstant ρ) :
    barMap (proper_rep (defining_valid ρ h)) = ρ := by
  apply MonoidHom.ext
  intro g
  change proj (assemble (entry (defining ρ h)) g) = ρ g
  rw [unpack]
  exact proj_sec _

/-- Fix the first superdiagonal of a matrix family. A value is obtained from
any locally constant choice of all remaining entries satisfying the quotient laws. -/
def product (A : Family G R n) : Set (H2 G R) :=
  {v | ∃ B : Family G R n, ∃ hb : Valid B,
    (∀ i j : Idx n, j.val = i.val + 1 → entry A i j = entry B i j) ∧ v = obstruction hb}

theorem self_mem {A : Family G R n} (ha : Valid A) : obstruction ha ∈ product A :=
  ⟨A,ha,fun _ _ _ => rfl,rfl⟩

theorem singleton {A : Family G R n} (ha : Valid A) (short : Vanishing G R n n) :
    product A = {obstruction ha} := by
  ext v
  constructor
  · rintro ⟨B,hb,adj,rfl⟩
    exact (unique_obstruction ha hb short adj).symm
  · rintro (e : v = obstruction ha)
    exact e.symm ▸ self_mem ha

/-- For at least two characters, vanishing is precisely solvability with fixed
first superdiagonal. It does not specify any higher entries. -/
theorem contains_zero (hn : 0 < n) (A : Family G R n) :
    0 ∈ product A ↔ ∃ ρ : G →* U R n, ∃ hρ : IsLocallyConstant ρ,
      ∀ i j : Idx n, j.val = i.val + 1 →
        entry A i j = entry (⟨ρ,hρ⟩ : Family G R n) i j := by
  constructor
  · rintro ⟨B,hb,adj,z⟩
    obtain ⟨ρ,hρ,p⟩ := (lift_criterion hb).mpr z.symm
    refine ⟨ρ,hρ,?_⟩
    intro i j ij
    have proper : ¬ (i = 0 ∧ j = last n) := by
      rintro ⟨rfl,rfl⟩
      change n + 1 = 0 + 1 at ij
      omega
    exact (adj i j ij).trans (proj_entry_eq (fun g => (p g).symm) i j proper)
  · rintro ⟨ρ,hρ,adj⟩
    let B : Family G R n := ⟨ρ,hρ⟩
    have hb : Valid B := fun g h => congrArg proj (map_mul ρ g h).symm
    exact ⟨B,hb,adj,((lift_criterion hb).mp ⟨ρ,hρ,fun _ => rfl⟩).symm⟩


end Massey
end GaloisEmbeddingAndMassey
