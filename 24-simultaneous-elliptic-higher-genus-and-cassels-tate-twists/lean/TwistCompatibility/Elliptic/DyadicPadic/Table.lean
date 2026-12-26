import TwistCompatibility.Elliptic.DyadicPadic.Generators

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (Distinct)
open TwistCompatibility.Elliptic.Dyadic (classify unit_rep table_of_units layer representative
  unboundedGenerators columns basis_span)

variable {h k : ℚ_[2]} {v : Fin 2} {t : ℕ} {u d : ℤ}

/-- The set of pairs in a layer, in the original six-bit convention. -/
def entries (j : Fin 56) (b : ℕ) : Set ℕ := {x | x ∈ layer j b}

theorem eight (j : Fin 56) {b : ℕ} (hb : b ∈ Boundary.units) :
    (entries j b).ncard = 8 := by
  have he : entries j b = ((layer j b).eraseDups.toFinset : Set ℕ) := by
    ext
    simp [entries]
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup (Boundary.erased_distinct _)]
  exact (Boundary.dyadic_bounds j b hb).2.1

theorem exact_table (s : Distinct h k) (ht : 0 < t) (hh : Rep (v.val+t) h (u*d))
    (hk : Rep v.val k d) (hu : Odd u) :
    codes s = entries (classify v t ht u) (representative d) := by
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ ((Set.toFinite (image s : Set Plane)).image packed)
  · intro z hz
    change z ∈ layer (classify v t ht u) (representative d) at hz
    rw [← table_of_units v ht hu hk.1] at hz
    exact fold_mem s _ (generators s v.isLt ht hh hk hu) z hz
  · rw [eight _ (unit_rep hk.1).1]
    exact codes_le s

theorem table_iff (ht : 0 < t) (hh : Rep (v.val+t) h (u*d)) (hk : Rep v.val k d)
    (hu : Odd u) (a b c : Cl2) :
    (a,b,c) ∈ Set.range (kummerMap2 h k) ↔ a+b+c = 0 ∧
      pack a b ∈ layer (classify v t ht u) (representative d) := by
  have s := distinct hh hk (by omega)
  rw [range_iff s,hit_image s,← codes_iff s,exact_table s ht hh hk hu]
  rfl

theorem table_dimension (s : Distinct h k) (ht : 0 < t) (hh : Rep (v.val+t) h (u*d))
    (hk : Rep v.val k d) (hu : Odd u) : Module.finrank (ZMod 2) (image s) = 3 := by
  apply Nat.pow_right_injective (by decide : 1 < 2)
  change 2^Module.finrank (ZMod 2) (image s) = (2:ℕ)^3
  rw [← codes_size,exact_table s ht hh hk hu,eight _ (unit_rep hk.1).1]

/-- The actual points, encoded in the eight-coordinate boundary with zero
real part, give exactly the space spanned by the published three columns. -/
theorem matrix_image (s : Distinct h k) (ht : 0 < t) (hh : Rep (v.val+t) h (u*d))
    (hk : Rep v.val k d) (hu : Odd u) (b : Fin 4) (hd : representative d = 2*b.val+1) :
    Boundary.vec '' codes s =
      (Boundary.localSpace (columns (classify v t ht u) b) : Set Boundary.V) := by
  rw [basis_span,exact_table s ht hh hk hu,hd,layer,Boundary.dyadic,
    Boundary.localSpace_eq _ (Boundary.closed_span _)]
  rfl

def gap (j : Fin 56) : ℕ := j.val/4%7 + 1

def depth (j : Fin 56) : Fin 2 := ⟨j.val/28,by omega⟩

def unit (j : Fin 56) : ℤ := 2*↑(j.val%4) + 1

def twist (b : Fin 4) : ℤ := 2*(b.val : ℤ) + 1

def leftRoot (j : Fin 56) (b : Fin 4) : ℤ :=
  2^((depth j).val+gap j)*(unit j*twist b)

def rightRoot (j : Fin 56) (b : Fin 4) : ℤ := 2^(depth j).val * twist b

theorem gap_pos (j : Fin 56) : 0 < gap j := Nat.succ_pos _

theorem identify (j : Fin 56) : classify (depth j) (gap j) (gap_pos j) (unit j) = j := by
  revert j
  decide +kernel

theorem all_layers (j : Fin 56) (b : Fin 4) :
    ∃ s : Distinct (leftRoot j b : ℚ_[2]) (rightRoot j b : ℚ_[2]),
      codes s = entries j (2*b.val+1) ∧ (codes s).ncard = 8 ∧
      Boundary.vec '' codes s = (Boundary.localSpace (columns j b) : Set Boundary.V) := by
  have hu : Odd (unit j) := ⟨↑(j.val%4),rfl⟩
  have hd : Odd (twist b) := ⟨↑b.val,rfl⟩
  have hb : representative (twist b) = 2*b.val+1 := by revert b; decide +kernel
  have hh := rep_int ((depth j).val+gap j) (hu.mul hd)
  have hk := rep_int (depth j).val hd
  have s := distinct hh hk (by have := gap_pos j; omega)
  refine ⟨s,?_,?_,?_⟩
  · have he := exact_table s (gap_pos j) hh hk hu
    rw [identify,hb] at he
    exact he
  · change (codes s).ncard = 8
    rw [codes_size,table_dimension s (gap_pos j) hh hk hu]
    rfl
  · have he := matrix_image s (gap_pos j) hh hk hu b hb
    rw [identify] at he
    exact he

theorem witness_iff (j : Fin 56) (d : Fin 4) (a b c : Cl2) :
    (a,b,c) ∈ Set.range (kummerMap2 (leftRoot j d) (rightRoot j d)) ↔
    a+b+c = 0 ∧ pack a b ∈ layer j (2*d.val+1) := by
  obtain ⟨s,he,_⟩ := all_layers j d
  rw [range_iff s,hit_image s,← codes_iff s,he]
  rfl

end TwistCompatibility.Elliptic.DyadicPadic
