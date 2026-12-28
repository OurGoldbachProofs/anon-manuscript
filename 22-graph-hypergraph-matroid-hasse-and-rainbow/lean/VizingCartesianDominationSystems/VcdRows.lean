import VizingCartesianDominationSystems.VcdTranspose
import VizingCartesianDominationSystems.VcdWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*}

noncomputable def row [Fintype W] (D : Finset (V × W)) (x : V) : Finset W :=
  select Finset.univ fun y => (x,y) ∈ D

noncomputable def loadAt [Fintype W] (D : Finset (V × W)) (x : V) := (row D x).card

theorem in_row [Fintype W] {D : Finset (V × W)} {x : V} {y : W} :
    y ∈ row D x ↔ (x,y) ∈ D := by simp [row, selected]

variable [Fintype V] [Fintype W] (D : Finset (V × W))

theorem matrix_count (S : Finset V) (T : Finset W) :
    (∑ x ∈ S, (select (row D x) (· ∈ T)).card) =
    ∑ y ∈ T, (select (row (flipSet D) y) (· ∈ S)).card := by
  have e (x : V) : select (row D x) (· ∈ T) = select T (fun y => (x,y) ∈ D) := by
    ext y; simp [selected, in_row, and_comm]
  simp_rw [e]
  rw [count_swap]
  exact Finset.sum_congr rfl fun y _ => congrArg Finset.card
    (by ext x; simp [selected, in_row, flip_mem, and_comm])

theorem total_load : ∑ x, loadAt D x = D.card := by
  classical
  have e : D = select Finset.univ (· ∈ D) := by ext; simp [selected]
  conv => rhs; rw [e]
  unfold loadAt row select
  simp only [Finset.card_filter, Fintype.sum_prod_type]

noncomputable def mass (T : Finset W) := ∑ y ∈ T, loadAt (flipSet D) y

theorem mass_rows (T : Finset W) :
    mass D T = ∑ x, (select (row D x) (· ∈ T)).card := by
  rw [matrix_count]
  exact Finset.sum_congr rfl fun y _ => congrArg Finset.card (by ext; simp [selected])

theorem mass_all : mass D Finset.univ = D.card :=
  (total_load (flipSet D)).trans (flip_card D)

theorem mass_split (H : SimpleGraph W) (P : Finset W) :
    mass D (cloud H P) + mass D (missed H P) = D.card :=
  (sum_part Finset.univ (Hits H P) (loadAt (flipSet D))).trans (mass_all D)

omit [Fintype W] in
theorem mass_mono {S T : Finset W} (hst : S ⊆ T) : mass D S ≤ mass D T :=
  Finset.sum_le_sum_of_subset hst

noncomputable def project (T : Finset W) : Finset V :=
  select Finset.univ fun x => ∃ y ∈ T, (x,y) ∈ D

omit [Fintype W] in
theorem projects {T : Finset W} {x : V} :
    x ∈ project D T ↔ ∃ y ∈ T, (x,y) ∈ D := by simp [project, selected]

theorem project_size (T : Finset W) : (project D T).card ≤ mass D T := by
  rw [mass_rows]
  calc
    _ = ∑ _x ∈ project D T, 1 := by rw [const_sum, Nat.mul_one]
    _ ≤ ∑ x ∈ project D T, (select (row D x) (· ∈ T)).card := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨y, hy, hd⟩ := (projects D).mp hx
      exact Finset.card_pos.mpr ⟨y, selected.mpr ⟨in_row.mpr hd, hy⟩⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end VizingCartesianDominationSystems
