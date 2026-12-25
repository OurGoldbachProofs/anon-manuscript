import CondensedDeep.Residues

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

local notation "Fr" => LiquidNullSequence.Free
variable {T : LightProfinite.{0}} {w : ℕ → ℕ}

lemma prefix_injective (hw : ∀ i, 2 ≤ w i) {f g : Fr T ⟶ ProdZ}
    (h : ∀ i t, prefixSum w (prodCoeffs T f) i t = prefixSum w (prodCoeffs T g) i t) :
    f = g := by
  apply (prodCoeffs T).injective
  funext i
  apply LocallyConstant.ext
  intro t
  have he := h (i+1) t
  rw [prefix_eval, prefix_eval, h i t, add_right_inj] at he
  exact mul_left_cancel₀ (show (place w i : ℤ) ≠ 0 by exact_mod_cast (place_pos hw i).ne') he

lemma right_head (g : Fr T ⟶ ProdZ) (t : T) : prodCoeffs T (g ≫ right) 0 t = 0 := by
  rw [prodCoeffs_apply, Category.assoc, right_zero, comp_zero, map_zero (unitCoeffs T)]
  rfl

lemma right_tail (g : Fr T ⟶ ProdZ) (n : ℕ) (t : T) :
    prodCoeffs T (g ≫ right) (n+1) t = prodCoeffs T g n t := by
  rw [prodCoeffs_apply, Category.assoc, right_succ, prodCoeffs_apply]

lemma carry (hw : ∀ i, 2 ≤ w i) (f : Fr T ⟶ ProdZ)
    (h : ∀ i, (f ≫ cokernel.π (radix w)) ≫ reduction w i = 0) :
    ∃ g, g ≫ radix w = f := by
  let x := prodCoeffs T f
  let c (n : ℕ) : LocallyConstant T ℤ :=
    (prefixSum w x (n+1)).map (fun a : ℤ => -(a / place w (n+1)))
  let g := (prodCoeffs T).symm c
  have hg : prodCoeffs T g = c := AddEquiv.apply_symm_apply _ _
  refine ⟨g, prefix_injective hw ?_⟩
  intro n t
  rw [radix, ← Category.assoc, tower_prefix, right_head]
  cases n with
  | zero => rw [right_head, mul_zero, sub_zero]; rfl
  | succ n =>
    rw [right_tail, hg]
    have he := reduction_eval w (n+1) f t
    rw [h, map_zero (readLC T (A := ZMod _))] at he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he.symm
    change 0 - (place w (n+1) : ℤ) * -(prefixSum w x (n+1) t / place w (n+1)) = _
    rw [mul_neg, zero_sub, neg_neg, Int.mul_ediv_cancel_of_dvd hd]

theorem reductions_separate (hw : ∀ i, 2 ≤ w i) (f : Fr T ⟶ Completion w)
    (h : ∀ i, f ≫ reduction w i = 0) : f = 0 := by
  obtain ⟨U,p,g,hp,hg⟩ := LightCondMod.factorsThru_lightProfinite_epi_of_epi ℤ
    (cokernel.π (radix w)) (S := T) f
  have : Epi (freeProfinite.map p) := epi_freeMap p ((LightProfinite.epi_iff_surjective p).mp hp)
  apply (cancel_epi (freeProfinite.map p)).mp
  rw [hg, comp_zero]
  obtain ⟨v,rfl⟩ := carry hw g (by intro i; rw [← hg, Category.assoc, h, comp_zero])
  rw [Category.assoc, cokernel.condition, comp_zero]

def transition (w : ℕ → ℕ) (n : ℕ) : ZMod (place w (n+1)) →+* ZMod (place w n) :=
  ZMod.castHom (show place w n ∣ place w (n+1) from dvd_mul_left _ _) _

abbrev Family (w : ℕ → ℕ) (T : LightProfinite.{0}) :=
  ∀ n : ℕ, LocallyConstant T (ZMod (place w n))

def Compatible (x : Family w T) : Prop :=
  ∀ (n : ℕ) (t : T), transition w n (x (n+1) t) = x n t

def residues (f : Fr T ⟶ Completion w) : Family w T :=
  fun n => readLC T (f ≫ reduction w n)

theorem residues_compatible (f : Fr T ⟶ Completion w) : Compatible (residues f) := by
  obtain ⟨U,p,g,hp,hg⟩ := LightCondMod.factorsThru_lightProfinite_epi_of_epi ℤ
    (cokernel.π (radix w)) (S := T) f
  intro i t
  obtain ⟨u,rfl⟩ := (LightProfinite.epi_iff_surjective p).mp hp t
  have e (n : ℕ) : residues f n (p u) =
      ((prefixSum w (prodCoeffs U g) n u : ℤ) : ZMod (place w n)) := by
    unfold residues
    rw [← readLC_pull p, ← Category.assoc, hg, reduction_eval]
  rw [e, e, map_intCast, prefix_eval, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero]

def representatives (x : Family w T) (n : ℕ) : LocallyConstant T ℤ :=
  (x n).map (fun a : ZMod (place w n) => (a.val : ℤ))

lemma rep_cast (hw : ∀ i, 2 ≤ w i) (x : Family w T) (n : ℕ) (t : T) :
    ((representatives x n t : ℤ) : ZMod (place w n)) = x n t := by
  let : NeZero (place w n) := ⟨(place_pos hw n).ne'⟩
  change (((x n t).val : ℤ) : ZMod (place w n)) = _
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma rep_dvd (hw : ∀ i, 2 ≤ w i) {x : Family w T} (hx : Compatible x) (n : ℕ) (t : T) :
    (place w n : ℤ) ∣ representatives x (n+1) t - representatives x n t := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  rw [rep_cast hw x n, ← hx n t, ← rep_cast hw x (n+1), map_intCast]

theorem residues_surjective (hw : ∀ i, 2 ≤ w i) {x : Family w T} (hx : Compatible x) :
    ∃ f : Fr T ⟶ Completion w, residues f = x := by
  let y (i : ℕ) := (representatives x (i+1) - representatives x i).map
    (fun a : ℤ => a / place w i)
  have hy (i : ℕ) (t : T) : prefixSum w y i t = representatives x i t := by
    induction i with
    | zero =>
      change (0 : ℤ) = ((x 0 t).val : ℤ)
      have he : (x 0 t).val < 1 :=
        @ZMod.val_lt (place w 0) ⟨(place_pos hw 0).ne'⟩ (x 0 t)
      omega
    | succ i ih =>
      rw [prefix_eval, ih]
      change _ + _ * ((representatives x (i+1) t - representatives x i t) / place w i) = _
      rw [Int.mul_ediv_cancel_of_dvd (rep_dvd hw hx i t), add_sub_cancel]
  refine ⟨(prodCoeffs T).symm y ≫ cokernel.π (radix w), ?_⟩
  funext i
  apply LocallyConstant.ext
  intro t
  rw [residues, reduction_eval, AddEquiv.apply_symm_apply, hy, rep_cast hw]

/-- Objectwise inverse-limit identification on every compact test, including non-projective ones. -/
def completionSections (hw : ∀ i, 2 ≤ w i) (T : LightProfinite.{0}) :
    (Fr T ⟶ Completion w) ≃ {x : Family w T // Compatible x} :=
  Equiv.ofBijective (fun f => ⟨residues f, residues_compatible f⟩) (by
    constructor
    · intro f g h
      apply sub_eq_zero.mp
      apply reductions_separate hw
      intro i
      rw [Preadditive.sub_comp, sub_eq_zero]
      apply (readLC T).injective
      exact congrFun (congrArg Subtype.val h) i
    · rintro ⟨x,hx⟩
      obtain ⟨f,hf⟩ := residues_surjective hw hx
      exact ⟨f,Subtype.ext hf⟩)

lemma residues_natural {U : LightProfinite.{0}} (p : U ⟶ T)
    (f : Fr T ⟶ Completion w) (i : ℕ) (u : U) :
    residues (freeProfinite.map p ≫ f) i u = residues f i (p u) := by
  unfold residues
  rw [Category.assoc, readLC_pull]

lemma residues_add (f g : Fr T ⟶ Completion w) (i : ℕ) :
    residues (f+g) i = residues f i + residues g i := by
  unfold residues
  rw [Preadditive.add_comp, map_add]

end CondensedDeep
