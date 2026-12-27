import AlonTarsiAndRotaBasisSystems.AtrDriskoMarks

/-!
# One unrestricted row

On the square grid, a common color prescribed at every diagonal position
except one must also occur at the last diagonal position. This lets a
single unrestricted row enter the alternating sum. The reduction works
with triangular operators of arbitrary common weights.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {m : ℕ} {K : Type*} [Field K]

def grid (m : ℕ) : Ports (m + 1) (m + 1) where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv := by rintro ⟨j,k⟩; exact Prod.ext (add_sub_cancel_right j k) rfl
  right_inv := by rintro ⟨i,k⟩; exact Prod.ext (sub_add_cancel i k) rfl

abbrev Paint (m : ℕ) := Palette (m + 1) (m + 1)
abbrev EdgeData (m : ℕ) (K : Type*) := Edges (m + 1) (m + 1) K

def contraction (A : EdgeData m K) : K :=
  ∑ ρ : Paint m, parity K ρ * ∏ i, (collect (grid m) A ρ i).det

theorem contract_factor (A : EdgeData m K) (B : Fin (m + 1) → Square (m + 1) K) :
    alternatingSum (grid m) A B = contraction A * ∏ i, (B i).det := by
  rw [transfer, contraction, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp_rw [Matrix.det_mul]
  rw [Finset.prod_mul_distrib, mul_assoc]

def coupling (A : EdgeData m K) (ρ τ : Paint m) : K :=
  ∏ j, ∏ k, A (j,k) (ρ j k) (τ (j+k) k)

theorem coupled_sum (A : EdgeData m K) :
    contraction A =
      ∑ ρ : Paint m, parity K ρ * ∑ τ : Paint m, parity K τ * coupling A ρ τ := by
  rw [contraction]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [expand_columns]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => congrArg _ ?_)
  rw [coupling, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
  symm
  refine Fintype.prod_equiv (grid m) _ _ ?_
  rintro ⟨j,k⟩
  simp only [collect, Matrix.of_apply, read_port, Prod.mk.eta, Equiv.symm_apply_apply]
  rfl

/-- A common ordering in which every off-diagonal entry strictly raises weight.
Every constrained diagonal edge has exactly one surviving color. -/
def Pivot (A : EdgeData m K) (w : Fin (m + 1) → ℕ) : Prop :=
  (∀ e a b, A e a b ≠ 0 → a = b ∨ w a < w b) ∧
  (∀ j k a, k ≠ 0 → A (j,k) a a = 1) ∧
  (∀ j, A (j,0) 0 0 = 1) ∧
  (∀ j a, j ≠ 0 → a ≠ 0 → A (j,0) a a = 0)

def Aligned (ρ τ : Paint m) : Prop :=
  (∀ j k, ρ j k = τ (j+k) k) ∧ ∀ j, ρ j 0 = 0

variable {A : EdgeData m K} {w : Fin (m + 1) → ℕ}

theorem Pivot.aligned (ha : Pivot A w) {ρ τ : Paint m} (hn : coupling A ρ τ ≠ 0) :
    Aligned ρ τ := by
  have he (j k : Fin (m + 1)) : A (j,k) (ρ j k) (τ (j+k) k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp
      (Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ _)) k (Finset.mem_univ _)
  have hd (e : Fin (m + 1) × Fin (m + 1)) :
      ρ e.1 e.2 = τ (e.1 + e.2) e.2 ∨ w (ρ e.1 e.2) < w (τ (e.1 + e.2) e.2) :=
    ha.1 _ _ _ (he _ _)
  have hs (υ : Paint m) :
      (∑ e : Fin (m+1) × Fin (m+1), w (υ e.1 e.2)) =
        ∑ _i : Fin (m+1), ∑ k, w k := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (υ i) w
  have hh : (∑ e : Fin (m+1) × Fin (m+1), w (ρ e.1 e.2)) =
      ∑ e : Fin (m+1) × Fin (m+1), w (τ (e.1 + e.2) e.2) := by
    rw [hs ρ, ← hs τ]
    exact Fintype.sum_equiv (grid m).symm _ _ fun e =>
      congrArg (fun z => w (τ z.1 z.2)) ((grid m).apply_symm_apply e).symm
  have haz := (Finset.sum_eq_sum_iff_of_le (f := fun e => w (ρ e.1 e.2))
    (g := fun e => w (τ (e.1 + e.2) e.2)) (fun e _ =>
      (hd e).elim (fun h => (congrArg w h).le) LT.lt.le)).mp hh
  have hc (j k : Fin (m + 1)) : ρ j k = τ (j+k) k :=
    (hd (j,k)).resolve_right (fun h => h.ne (haz _ (Finset.mem_univ _)))
  have hp (j : Fin (m + 1)) (hj : j ≠ 0) : ρ j 0 = 0 := by
    by_contra h
    exact he j 0 (by rw [← hc, ha.2.2.2 j _ hj h])
  refine ⟨hc, fun j => ?_⟩
  by_cases hj : j = 0
  · subst j
    obtain ⟨k, hk⟩ := (ρ 0).surjective 0
    by_cases h : k = 0
    · exact h ▸ hk
    rw [hc, zero_add] at hk
    have hh₀ := hp k h
    rw [hc, add_zero] at hh₀
    exact (h ((τ k).injective (hk.trans hh₀.symm))).elim
  · exact hp _ hj

theorem Pivot.coupling_eq (ha : Pivot A w) (ρ τ : Paint m) [Decidable (Aligned ρ τ)] :
    coupling A ρ τ = if Aligned ρ τ then 1 else 0 := by
  split
  · rename_i h
    refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun k _ => ?_
    rw [← h.1]
    by_cases hk : k = 0
    · rw [hk, h.2, ha.2.2.1]
    · exact ha.2.1 _ _ _ hk
  · rename_i h
    exact not_not.mp (mt ha.aligned h)

theorem Pivot.equal {A' : EdgeData m K} {w' : Fin (m + 1) → ℕ}
    (ha : Pivot A w) (hb : Pivot A' w') : contraction A = contraction A' := by
  classical
  rw [coupled_sum, coupled_sum]
  simp_rw [ha.coupling_eq, hb.coupling_eq]

/-- A reference family with coordinate projections at every diagonal position. -/
def reference (m : ℕ) (K : Type*) [Field K] : EdgeData m K :=
  fun e => if e.2 = 0 then Matrix.of (fun i j => if i = 0 ∧ j = 0 then 1 else 0) else 1

theorem reference_pivot : Pivot (reference m K) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e a b hab
    left
    by_cases h : e.2 = 0
    · simp [reference, h] at hab
      exact hab.1.trans hab.2.symm
    · simpa [reference, h, Matrix.one_apply] using hab
  · intro j k a hk
    simp [reference, hk]
  · intro j
    simp [reference]
  · intro j a _ ha
    simp [reference, ha]

def extend (ρ : Palette (m + 1) m) : Paint m :=
  fun i => Equiv.Perm.decomposeFin.symm (0, ρ i)

theorem extend_injective : Function.Injective (extend (m := m)) := by
  intro ρ υ h
  funext i
  exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective (congrFun h i))

theorem extend_range {ρ : Paint m} (h : ∀ i, ρ i 0 = 0) : ρ ∈ Set.range extend := by
  refine ⟨fun i => (Equiv.Perm.decomposeFin (ρ i)).2, ?_⟩
  funext i
  have e := Equiv.Perm.decomposeFin.symm_apply_apply (ρ i)
  have hf : (Equiv.Perm.decomposeFin (ρ i)).1 = 0 := by
    rw [← h i]
    conv_rhs => rw [← e]
    exact Equiv.Perm.decomposeFin_symm_apply_zero _ _ |>.symm
  change Equiv.Perm.decomposeFin.symm _ = _
  rw [← hf]
  exact e

theorem extend_parity (ρ : Palette (m + 1) m) : parity K (extend ρ) = parity K ρ := by
  simp [parity, extend]

theorem ref_row (ρ : Paint m) (i l : Fin (m + 1)) :
    collect (grid m) (reference m K) ρ i 0 l = if ρ i 0 = 0 ∧ l = 0 then 1 else 0 := by
  change (if (0 : Fin (m + 1)) = 0 then
    Matrix.of (fun a b => if a = 0 ∧ b = 0 then (1 : K) else 0) else
      (1 : Square (m + 1) K)) (ρ (i - 0) 0) l = _
  rw [sub_zero, ite_eq_left rfl]
  rfl

theorem ref_det (ρ : Palette (m + 1) m) (i : Fin (m + 1)) :
    (collect (grid m) (reference m K) (extend ρ) i).det =
      (collect (offDiagonal m) (fun _ => (1 : Square m K)) ρ i).det := by
  rw [Matrix.det_succ_row_zero, Fintype.sum_eq_single 0]
  · rw [ref_row, Fin.val_zero, pow_zero, Fin.succAbove_zero]
    have he : extend ρ i 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero _ _
    rw [ite_eq_left ⟨he, rfl⟩, one_mul, one_mul]
    congr 1
    ext l k
    change reference m K (i - l.succ,l.succ) (extend ρ (i - l.succ) l.succ) k.succ =
      (1 : Square m K) (ρ (i - l.succ) l) k
    simp [reference, extend, Matrix.one_apply]
  · intro l hl
    rw [ref_row, ite_eq_right (fun h => hl h.2), mul_zero, zero_mul]

theorem reference_contraction :
    contraction (reference m K) =
      ((Equiv.Perm.sign (offDiagonal m) : ℤ) : K) *
        (coversSum m (neighbors (offDiagonal m)) : K) := by
  rw [← Int.cast_mul, ← signed_sum (off_simple m), Int.cast_sum, contraction]
  symm
  refine Fintype.sum_of_injective extend extend_injective _ _ ?_ ?_
  · intro ρ hρ
    obtain ⟨i, hi⟩ := not_forall.mp (mt extend_range hρ)
    have hd : (collect (grid m) (reference m K) ρ i).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero 0
      intro l
      rw [ref_row, ite_eq_right (fun h => hi h.1)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hd, mul_zero]
  · intro ρ
    have hu : Unitriangular (fun _ : Fin (m+1) × Fin m => (1 : Square m K)) :=
      ⟨fun _ _ _ h => Matrix.one_apply_ne h.ne', fun _ _ => Matrix.one_apply_eq _⟩
    rw [extend_parity, ← index_weight hu]
    simp_rw [ref_det]

theorem Pivot.assign (ha : Pivot A w) (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (B : Fin (m + 1) → Square (m + 1) K) (hb : ∀ i, (B i).det ≠ 0) :
    ∃ σ : Paint m, ∀ j, (receive (grid m) A B σ j).det ≠ 0 := by
  have hn : alternatingSum (grid m) A B ≠ 0 := by
    rw [contract_factor, ha.equal reference_pivot, reference_contraction]
    exact mul_ne_zero (mul_ne_zero
      (((Equiv.Perm.sign (offDiagonal m)).isUnit.map (Int.castRingHom K)).ne_zero) ht)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨σ, fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) j (Finset.mem_univ _)⟩

end

end Atr.Drisko
