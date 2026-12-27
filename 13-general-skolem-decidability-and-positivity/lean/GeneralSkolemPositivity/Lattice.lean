import GeneralSkolemPositivity.Blocks
import GeneralSkolemPositivity.Arithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

open Finset

variable {I G : Type*} {K : Type} [Field K] [AddCommGroup G]

/-- Coordinates on a free quotient with a finite residue. A Smith basis
provides both maps. Surjectivity onto unused box entries is unnecessary. -/
structure Coordinates (G : Type*) [AddCommGroup G] (L : AddSubgroup G) where
  dim : ℕ
  period : ℕ
  free : G → Fin dim → ℤ
  tag : G → Fin period
  lift : Fin period → (Fin dim → ℤ) → G
  reduce : ∀ x, x - lift (tag x) (free x) ∈ L

/-- S-unit support and inverse logarithmic minor bounds. The second estimate
is purely metric and applies whether or not the blocks vanish. -/
structure UnitData (χ : Characters I G K) (c : I → K) (B : Finset (Finset I))
    (H : UniformHeight I K) extends Coordinates G (relation χ B) where
  weight : ℝ
  cost : ℝ
  slope : ℝ
  positive : 0 < slope
  support : ∀ x t, t ∈ B → H.radical t (exponential χ c x) ≤ weight
  inverseBound : ∀ x j, ∃ t ∈ B,
    slope * |(free x j : ℝ)| ≤ H.height t (exponential χ c x) + cost

variable {χ : Characters I G K} {c : I → K} {B : Finset (Finset I)}
    {H : UniformHeight I K}

noncomputable def boxRadius (D : UnitData χ c B H) : ℤ :=
  ⌊(H.A * (H.disc + D.weight) + H.B + D.cost) / D.slope⌋

theorem quotient_box (D : UnitData χ c B H) (hc : ∀ i, c i ≠ 0)
    (x : G) (hm : ∀ t ∈ B, MinimalZero (exponential χ c x) t) :
    ∀ j, |D.free x j| ≤ boxRadius D := by
  intro j
  obtain ⟨t, ht, hlow⟩ := D.inverseBound x j
  have hhigh := H.estimate t _ (hm t ht)
    (fun i _ => mul_ne_zero (hc i) (char_nonzero χ i x))
  apply Int.le_floor.mpr
  rw [Int.cast_abs, le_div_iff₀ D.positive, mul_comm]
  refine hlow.trans (add_le_add_left (hhigh.trans ?_) _)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (D.support x t ht) _) H.nonneg) _

def affineClass (L : AddSubgroup G) (a : G) : Set G := {x | x - a ∈ L}

theorem class_shift (L : AddSubgroup G) {a b : G} (h : a - b ∈ L) :
    affineClass L a = affineClass L b := by
  ext x
  change x - a ∈ L ↔ x - b ∈ L
  exact ⟨fun hx => by simpa using L.add_mem hx h, fun hx => by simpa using L.sub_mem hx h⟩

/-- Finite image of the exact stopping box, including the torsion labels. -/
theorem finite_classes (D : UnitData χ c B H) (hc : ∀ i, c i ≠ 0) :
    {C : Set G | ∃ x, (∀ t ∈ B, MinimalZero (exponential χ c x) t) ∧
      C = affineClass (relation χ B) x}.Finite := by
  classical
  let J := Set.Icc (-boxRadius D) (boxRadius D)
  let f : Fin D.period × (Fin D.dim → J) → Set G :=
    fun p => affineClass (relation χ B) (D.lift p.1 fun j => (p.2 j).val)
  apply (Set.finite_range f).subset
  rintro C ⟨x, hx, rfl⟩
  have hbox := quotient_box D hc x hx
  let z : Fin D.dim → J := fun j => ⟨D.free x j, abs_le.mp (hbox j)⟩
  exact ⟨(D.tag x, z), (class_shift _ (D.reduce x)).symm⟩

/-- Finitely many cosets, with explicit partition and translate certificates. -/
theorem pure_zero_union [Fintype I] (χ : Characters I G K) (c : I → K)
    (hc : ∀ i, c i ≠ 0) (H : UniformHeight I K)
    (data : ∀ B : Finset (Finset I), UnitData χ c B H) :
    ∃ F : Set (Set G), F.Finite ∧
      (∀ C ∈ F, ∃ B x, C = affineClass (relation χ B) x) ∧
      ∀ x, (∑ i, exponential χ c x i) = 0 ↔ ∃ C ∈ F, x ∈ C := by
  classical
  let pieces := fun B : Finset (Finset I) =>
    {C : Set G | ∃ x, (∀ t ∈ B, MinimalZero (exponential χ c x) t) ∧
      C = affineClass (relation χ B) x}
  let F := ⋃ B, ⋃ (_ : Partitions univ B), pieces B
  refine ⟨F, Set.finite_iUnion fun B =>
      Set.finite_iUnion fun _ => finite_classes (data B) hc, ?_, ?_⟩
  · intro C h
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp h
    obtain ⟨_, y, _, hy⟩ := Set.mem_iUnion.mp hB
    exact ⟨B, y, hy⟩
  intro x
  constructor
  · intro hz
    obtain ⟨B, hp, hb⟩ := partition_zero _ hz
    exact ⟨affineClass (relation χ B) x, Set.mem_iUnion.mpr
      ⟨B, Set.mem_iUnion.mpr ⟨hp, x, hb, rfl⟩⟩, by
        change x - x ∈ relation χ B
        rw [sub_self]; exact zero_mem _⟩
  · rintro ⟨C, hC, hx⟩
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hC
    obtain ⟨hp, y, hy, rfl⟩ := Set.mem_iUnion.mp hB
    change x - y ∈ relation χ B at hx
    simpa using translate_zero hp hy hx

/-- The variable-coefficient bound is transverse to the relation lattice. -/
theorem logarithmic_tube {a b d W p q δ E z M : ℝ}
    (ha : 0 ≤ a) (hd : 0 < δ)
    (upper : E ≤ a * (d + W) + b) (rad : W ≤ p * Real.log (M + 2) + q)
    {r s : ℝ} (lower : δ * |z| ≤ E + r * Real.log (M + 2) + s) :
    |z| ≤ ((a * p + r) * Real.log (M + 2) + (a * (d + q) + b + s)) / δ := by
  rw [le_div_iff₀ hd]
  linarith only [lower, upper, mul_le_mul_of_nonneg_left rad ha]

#print axioms quotient_box
#print axioms class_shift
#print axioms finite_classes
#print axioms pure_zero_union
#print axioms logarithmic_tube

end GeneralSkolemPositivity
