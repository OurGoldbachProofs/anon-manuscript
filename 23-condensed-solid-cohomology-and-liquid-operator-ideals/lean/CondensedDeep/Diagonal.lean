import CondensedDeep.Residues

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

/-- Inclusion in coordinate zero and the shift forgetting it. -/
def start : 𝟙_ LightCondAb ⟶ ProdZ :=
  Pi.lift (f := fun _ : ℕ => 𝟙_ LightCondAb) (fun i => if i = 0 then 𝟙 _ else 0)
def drop : ProdZ ⟶ ProdZ := Pi.lift (f := fun _ : ℕ => 𝟙_ LightCondAb)
  (fun i => prodπ (i+1))

lemma start_proj (i : ℕ) :
    start ≫ prodπ i = if i = 0 then 𝟙 _ else 0 := by
  unfold start
  change _ ≫ Pi.π (fun _ : ℕ => 𝟙_ LightCondAb) i = _
  rw [Pi.lift_comp_π]

lemma drop_proj (i : ℕ) : drop ≫ prodπ i = prodπ (i+1) := by
  unfold drop
  change _ ≫ Pi.π (fun _ : ℕ => 𝟙_ LightCondAb) i = _
  rw [Pi.lift_comp_π]

lemma split_head : prodπ 0 ≫ start + drop ≫ right = 𝟙 ProdZ := by
  apply Pi.hom_ext
  intro i
  change _ ≫ prodπ i = _ ≫ prodπ i
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, start_proj, Category.id_comp]
  cases i with
  | zero => rw [right_zero, ite_eq_left rfl, comp_zero, Category.comp_id, add_zero]
  | succ n => rw [right_succ, ite_eq_right (Nat.succ_ne_zero _), comp_zero, zero_add, drop_proj]

lemma start_fixed (w : ℕ → ℕ) : start ≫ tower w = start := by
  apply Pi.hom_ext
  intro i
  change _ ≫ prodπ i = _ ≫ prodπ i
  rw [Category.assoc, tower_proj, Preadditive.comp_sub, Preadditive.comp_nsmul,
    start_proj (i+1), ite_eq_right (Nat.succ_ne_zero _), smul_zero, sub_zero]

def diagonal (w : ℕ → ℕ) : 𝟙_ LightCondAb ⟶ Completion w :=
  start ≫ cokernel.π (radix w)

def modDiagonal (w : ℕ → ℕ) : Completion w ⟶ Circle w :=
  cokernel.desc (radix w) (cokernel.π (tower w))
    (by rw [radix, Category.assoc, cokernel.condition, comp_zero])

lemma project (w : ℕ → ℕ) :
    cokernel.π (radix w) ≫ modDiagonal w = cokernel.π (tower w) :=
  cokernel.π_desc _ _ _

lemma diagonal_zero (w : ℕ → ℕ) : diagonal w ≫ modDiagonal w = 0 := by
  rw [diagonal, Category.assoc, project, ← start_fixed w, Category.assoc, cokernel.condition,
    comp_zero]

lemma diagonal_mono {w : ℕ → ℕ} (hw : ∀ i, 2 ≤ w i) : Mono (diagonal w) := by
  have := radix_mono hw
  have := tower_mono hw
  apply Preadditive.mono_of_cancel_zero
  intro X f h
  rw [diagonal, ← Category.assoc] at h
  let g := Abelian.monoLift (radix w) (f ≫ start) h
  have he : g ≫ right = f ≫ start := by
    apply (cancel_mono (tower w)).mp
    rw [Category.assoc, Category.assoc, start_fixed]
    exact Abelian.monoLift_comp _ _ _
  have ha := congrArg (fun u => u ≫ prodπ 0) he
  rw [Category.assoc, Category.assoc, right_zero, start_proj, ite_eq_left rfl, comp_zero,
    Category.comp_id] at ha
  exact ha.symm

lemma project_first (w : ℕ → ℕ) :
    tower w ≫ cokernel.π (radix w) = prodπ 0 ≫ diagonal w := by
  calc
    _ = (prodπ 0 ≫ start + drop ≫ right) ≫ tower w ≫ cokernel.π (radix w) := by
      rw [split_head,Category.id_comp]
    _ = _ := by
      rw [Preadditive.add_comp, Category.assoc, ← Category.assoc start, start_fixed,
        Category.assoc drop, ← Category.assoc right, ← radix, cokernel.condition, comp_zero,
        add_zero, diagonal]

theorem diagonal_sequence {w : ℕ → ℕ} (hw : ∀ i, 2 ≤ w i) :
    (ShortComplex.mk (diagonal w) (modDiagonal w) (diagonal_zero w)).ShortExact := by
  have := diagonal_mono hw
  have := epi_of_epi_fac (project w)
  refine { exact := ShortComplex.exact_of_g_is_cokernel _ ?_ }
  apply CokernelCofork.IsColimit.ofπ' (modDiagonal w) (diagonal_zero w)
  intro X k hk
  have h : tower w ≫ cokernel.π (radix w) ≫ k = 0 := by
    rw [← Category.assoc, project_first, Category.assoc, hk, comp_zero]
  refine ⟨cokernel.desc _ _ h, ?_⟩
  apply (cancel_epi (cokernel.π (radix w))).mp
  rw [← Category.assoc, project, cokernel.π_desc]

end CondensedDeep
