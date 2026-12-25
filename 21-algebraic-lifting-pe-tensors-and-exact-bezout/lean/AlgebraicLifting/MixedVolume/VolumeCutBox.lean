import AlgebraicLifting.MixedVolume.VolumePlanar
import AlgebraicLifting.MixedVolume.VolumeLimit
import AlgebraicLifting.Core.LatticeSimplex

/-! # Rectangles with a simplex summand

Reflecting the cut corner identifies the missing lattice points with
an ordinary simplex of radius one less than the cut. The leading term
then gives its area, without appealing to a polygon area formula.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MeasureTheory Filter Topology Set
open AlgebraicLifting.Core

def cutBox (a b c : ℕ) : Set (Fin 2 → ℝ) :=
  Icc 0 ![(a : ℝ) + c, (b : ℝ) + c] ∩ {x | x 0 + x 1 ≤ (a : ℝ) + b + c}

theorem cutBox_mem (a b c : ℕ) (x : Fin 2 → ℝ) :
    x ∈ cutBox a b c ↔ (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ (x 0 ≤ (a : ℝ) + c ∧ x 1 ≤ (b : ℝ) + c) ∧
      x 0 + x 1 ≤ (a : ℝ) + b + c := by
  simp [cutBox, Pi.le_def, Fin.forall_fin_two, and_assoc]

theorem cutBox_compact (a b c : ℕ) : IsCompact (cutBox a b c) :=
  isCompact_Icc.inter_right (isClosed_le ((continuous_apply 0).add (continuous_apply 1))
    continuous_const)

theorem cutBox_convex (a b c : ℕ) : Convex ℝ (cutBox a b c) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (φ := fun _ : Fin 2 => ℝ) (R := ℝ) 0 +
    LinearMap.proj (φ := fun _ : Fin 2 => ℝ) (R := ℝ) 1
  exact (convex_Icc _ _).inter (convex_halfSpace_le L.isLinear _)

theorem cutBox_lattice_mem (a b c : ℕ) (x : Fin 2 → ℕ) :
    embed x ∈ cutBox a b c ↔ x 0 ≤ a + c ∧ x 1 ≤ b + c ∧ x 0 + x 1 ≤ a + b + c := by
  rw [cutBox_mem]
  simp [embed, and_assoc, ← Nat.cast_add]

abbrev CutBoxIndex (a b c : ℕ) := Fin (a + c + 1) × Fin (b + c + 1)

def cutBoxPredicate (a b c : ℕ) (p : CutBoxIndex a b c) := p.fst.val + p.snd.val ≤ a + b + c

def cutBoxPoints (a b c : ℕ) :
    {x : Fin 2 → ℕ // embed x ∈ cutBox a b c} ≃ {p // cutBoxPredicate a b c p} where
  toFun x :=
    let h := (cutBox_lattice_mem _ _ _ _).mp x.property
    ⟨(⟨x.val 0, Nat.lt_succ_of_le h.1⟩, ⟨x.val 1, Nat.lt_succ_of_le h.2.1⟩), h.2.2⟩
  invFun p := ⟨![p.val.fst.val,p.val.snd.val], (cutBox_lattice_mem _ _ _ _).mpr
    ⟨Nat.le_of_lt_succ p.val.fst.isLt, Nat.le_of_lt_succ p.val.snd.isLt, p.property⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

def cutBoxCorner (a b c : ℕ) :
    {p // ¬ cutBoxPredicate a b (c+1) p} ≃ Simplex.Points (fun _ : Fin 2 => 1) c where
  toFun p := ⟨![a + (c+1) - p.val.fst.val, b + (c+1) - p.val.snd.val], by
    have h := p.property
    unfold cutBoxPredicate at h
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    omega⟩
  invFun x := by
    have h := x.property
    simp only [Fin.sum_univ_two, mul_one] at h
    exact ⟨(⟨a + (c+1) - x.val 0, by omega⟩, ⟨b + (c+1) - x.val 1, by omega⟩), by
      unfold cutBoxPredicate
      dsimp only
      omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv x := by
    have h := x.property
    simp only [Fin.sum_univ_two, mul_one] at h
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> omega

theorem cutBox_count (a b c : ℕ) :
    latticeCount (cutBox a b c) + (c+1).choose 2 = (a+c+1)*(b+c+1) := by
  classical
  have hcard : Nat.card {p // ¬ cutBoxPredicate a b c p} = (c+1).choose 2 := by
    cases c with
    | zero =>
      have : IsEmpty {p // ¬ cutBoxPredicate a b 0 p} := by
        constructor
        intro p
        apply p.property
        unfold cutBoxPredicate
        omega
      simp
    | succ c =>
      rw [Nat.card_congr (cutBoxCorner a b c)]
      simpa only [Simplex.count, Fintype.card_fin] using Simplex.ordinary (ι := Fin 2) c
  rw [latticeCount, Nat.card_congr (cutBoxPoints a b c), ← hcard, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl _), Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem cutBox_dilate (a b c N : ℕ) (hN : 0 < N) :
    (N : ℝ) • cutBox a b c = cutBox (N*a) (N*b) (N*c) := by
  have hn : 0 < (N : ℝ) := by positivity
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hn.ne', cutBox_mem, cutBox_mem]
  simp only [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left (inv_pos.mpr hn),
    ← mul_add, inv_mul_le_iff₀ hn, Nat.cast_mul]

theorem cutBox_count_real (a b c : ℕ) :
    (latticeCount (cutBox a b c) : ℝ) =
      ((a : ℝ) + c + 1) * (b + c + 1 : ℝ) - (c + 1 : ℝ) * c / 2 := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (cutBox_count a b c)
  rw [Nat.cast_add, Nat.cast_choose_two] at h
  push_cast at h
  rw [add_sub_cancel_right] at h
  exact eq_sub_of_add_eq h

theorem cutBox_area (a b c : ℕ) :
    volume.real (cutBox a b c) = ((a : ℝ) + c) * (b + c : ℝ) - (c : ℝ)^2 / 2 := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht : Tendsto (fun N : ℕ => ((a : ℝ) + c + (N : ℝ)⁻¹) *
      (b + c + (N : ℝ)⁻¹ : ℝ) - (c + (N : ℝ)⁻¹ : ℝ) * c / 2) atTop
      (𝓝 (((a : ℝ) + c) * (b + c : ℝ) - (c : ℝ)^2 / 2)) := by
    simpa only [add_zero, pow_two] using
      ((tendsto_const_nhds (x := (a : ℝ) + c) |>.add hi).mul
        (tendsto_const_nhds (x := (b : ℝ) + c) |>.add hi)).sub
        (((tendsto_const_nhds (x := (c : ℝ)) |>.add hi).mul_const (c : ℝ)).div_const 2)
  apply tendsto_nhds_unique
    (latticeLimit_single _ (cutBox_compact a b c) (cutBox_convex a b c) (fun _ hx => hx.1.1))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [cutBox_dilate a b c N hN, cutBox_count_real, Fintype.card_fin]
  push_cast
  field_simp

theorem cutBox_rectangle (a b : ℕ) :
    cutBox a b 0 = Icc 0 ![(a : ℝ), (b : ℝ)] := by
  ext x
  simp only [cutBox_mem, Nat.cast_zero, add_zero, mem_Icc, Pi.le_def, Fin.forall_fin_two,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  grind

theorem cutBox_simplex (c : ℕ) :
    cutBox 0 0 c = {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (c : ℝ)} := by
  ext x
  simp only [cutBox_mem, Nat.cast_zero, zero_add, mem_ofPred_eq]
  grind

theorem cutBox_split (a b c : ℕ) :
    cutBox a b c = cutBox a b 0 + cutBox 0 0 c := by
  rw [cutBox_rectangle, cutBox_simplex]
  ext x
  rw [cutBox_mem, Set.mem_add]
  constructor
  · intro hx
    let p : Fin 2 → ℝ := ![min (x 0) a, min (x 1) b]
    refine ⟨p, ?_, x-p, ?_, by abel⟩
    · simp only [p, mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨le_min hx.1.1 (Nat.cast_nonneg _), le_min hx.1.2 (Nat.cast_nonneg _)⟩,
        min_le_right _ _, min_le_right _ _⟩
    simp only [p, mem_ofPred_eq, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [min_def]
    split_ifs <;> grind
  · rintro ⟨p, hp, y, hy, rfl⟩
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_ofPred_eq, Pi.add_apply] at hp hy ⊢
    grind

theorem cutBox_add_rectangle (a b d e : ℕ) :
    cutBox a b 0 + cutBox d e 0 = cutBox (a+d) (b+e) 0 := by
  simp only [cutBox_rectangle]
  ext x
  rw [Set.mem_add]
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    simp only [Pi.add_apply]
    grind
  · intro hx
    let p : Fin 2 → ℝ := ![min (x 0) a, min (x 1) b]
    refine ⟨p, ?_, x-p, ?_, by abel⟩
    all_goals
      simp only [p, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, min_def]
      split_ifs <;> grind

theorem cutBox_scale_simplex (c : ℕ) : cutBox 0 0 c = (c : ℝ) • cutBox 0 0 1 := by
  rcases c.eq_zero_or_pos with rfl | hc
  · rw [Nat.cast_zero, Set.zero_smul_set (show (cutBox 0 0 1).Nonempty from
      ⟨0, by simp [cutBox_mem]⟩), cutBox_rectangle]
    have h : ![((0 : ℕ) : ℝ), ((0 : ℕ) : ℝ)] = (0 : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp
    rw [h, Icc_self, singleton_zero]
  · rw [cutBox_dilate _ _ _ _ hc, mul_zero, mul_one]

theorem cutBox_add (a b c d e f : ℕ) :
    cutBox a b c + cutBox d e f = cutBox (a+d) (b+e) (c+f) := by
  rw [cutBox_split a b c, cutBox_split d e f, cutBox_split (a+d) (b+e) (c+f),
    add_add_add_comm, cutBox_add_rectangle, cutBox_scale_simplex c, cutBox_scale_simplex f,
    cutBox_scale_simplex (c+f), Nat.cast_add,
    (cutBox_convex 0 0 1).add_smul (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem cutBox_minkowski (a b c : ℕ) : cutBox a b c =
    Icc 0 ![(a : ℝ), (b : ℝ)] + (c : ℝ) • {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (1 : ℝ)} := by
  rw [cutBox_split, cutBox_rectangle, cutBox_scale_simplex, cutBox_simplex, Nat.cast_one]

/-- In these coordinates the boundary term is linear in the three lengths. -/
theorem cutBox_pick (a b c : ℕ) :
    (latticeCount (cutBox a b c) : ℝ) =
      volume.real (cutBox a b c) + (2*a + 2*b + 3*c : ℝ)/2 + 1 := by
  rw [cutBox_count_real, cutBox_area]
  ring

theorem mixedVolume_cutBox (a b c d e f : ℕ) :
    mixedVolume ![cutBox a b c, cutBox d e f] =
      (a : ℝ)*e + b*d + (a+b : ℝ)*f + (d+e : ℝ)*c + c*f := by
  rw [mixedVolume_planar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, cutBox_add,
    cutBox_area, cutBox_area, cutBox_area]
  push_cast
  ring

/-- The discrete mixed difference at the origin already equals the mixed area. -/
theorem mixedVolume_cutBox_pick (a b c d e f : ℕ) :
    mixedVolume ![cutBox a b c, cutBox d e f] =
      (latticeCount (cutBox a b c + cutBox d e f) : ℝ) -
        latticeCount (cutBox a b c) - latticeCount (cutBox d e f) + 1 := by
  rw [mixedVolume_planar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, cutBox_add,
    cutBox_pick, cutBox_pick, cutBox_pick]
  push_cast
  ring

theorem mixedVolume_cutBox_field64 :
    mixedVolume ![cutBox 42 42 2, cutBox 42 42 2] = 3868 := by
  rw [mixedVolume_cutBox]
  norm_num

end AlgebraicLifting.MixedVolume
