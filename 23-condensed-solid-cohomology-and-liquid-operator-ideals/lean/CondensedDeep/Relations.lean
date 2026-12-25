import CondensedDeep.Boundary

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {A : Type} [AddCommGroup A] {w : ℕ → ℕ}
abbrev Terms (A : Type) [AddCommGroup A] := ℕ →₀ A

def act (d : ProdZ ⟶ ProdZ) (A : Type) [AddCommGroup A] : Terms A →+ Terms A :=
  AddMonoidHom.mk' (fun x => coeff A (d ≫ (hom_prodZ_discrete_equiv A).symm x))
    (by intro x y; rw [map_add, Preadditive.comp_add, map_add])

lemma act_coeff (d : ProdZ ⟶ ProdZ) (f : ProdZ ⟶ disc A) :
    act d A (coeff A f) = coeff A (d ≫ f) := by
  let e := hom_prodZ_discrete_equiv A
  change coeff A (d ≫ e.symm (e f)) = _
  rw [AddEquiv.symm_apply_apply]

lemma act_comp (d e : ProdZ ⟶ ProdZ) (x : Terms A) :
    act (d ≫ e) A x = act d A (act e A x) := by
  obtain ⟨f,rfl⟩ := coeff_surjective x
  rw [act_coeff, act_coeff, act_coeff, Category.assoc]

lemma classes_exact {d : ProdZ ⟶ ProdZ} (hd : Mono d) (x : Terms A) :
    classes hd A x = 0 ↔ ∃ y, act d A y = x := by
  rw [classes_ker]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,act_coeff d g⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨g,rfl⟩ := coeff_surjective y
    exact ⟨g,(act_coeff d g).symm⟩

lemma act_right (x : Terms A) (i : ℕ) : act right A x i = x (i+1) := by
  obtain ⟨f,rfl⟩ := coeff_surjective x
  rw [act_coeff, transpose_right]

lemma act_right_onto : Function.Surjective (act right A) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v, map_add _ _ _⟩
  | single n a =>
    refine ⟨Finsupp.single (n+1) a, ?_⟩
    apply Finsupp.ext
    intro i
    simp only [act_right, Finsupp.single_apply, Nat.succ.injEq]

lemma act_right_ker (x : Terms A) :
    act right A x = 0 ↔ ∃ a, x = Finsupp.single 0 a := by
  constructor
  · intro h
    refine ⟨x 0, ?_⟩
    apply Finsupp.ext
    rintro (_|i)
    · simp
    · rw [← act_right, h]; simp
  · rintro ⟨a,rfl⟩
    apply Finsupp.ext
    intro i
    rw [act_right]; simp

lemma act_tower_single (w : ℕ → ℕ) (n : ℕ) (a : A) :
    act (tower w) A (Finsupp.single n a) =
      Finsupp.single n a - Finsupp.single (n+1) (w n • a) := by
  obtain ⟨f,hf⟩ := coeff_surjective (Finsupp.single n a)
  rw [← hf, act_coeff]
  apply Finsupp.ext
  rintro (_|i)
  · rw [transpose_zero, Finsupp.sub_apply]
    simp
  · rw [transpose_succ, hf, Finsupp.sub_apply]
    by_cases h : n = i
    · subst i; simp
    · simp [Finsupp.single_apply,h]

def reduced (hw : ∀ i, 2 ≤ w i) (A : Type) [AddCommGroup A] :
    Terms A →+ Ext.{0} (Completion w) (disc A) 1 :=
  (classes (radix_mono hw) A).comp (act right A)

lemma reduced_onto (hw : ∀ i, 2 ≤ w i) : Function.Surjective (reduced hw A) :=
  (classes_onto (radix_mono hw)).comp act_right_onto

lemma reduced_exact (hw : ∀ i, 2 ≤ w i) (x : Terms A) :
    reduced hw A x = 0 ↔ ∃ a, classes (tower_mono hw) A (x - Finsupp.single 0 a) = 0 := by
  change classes (radix_mono hw) A (act right A x) = 0 ↔ _
  rw [classes_exact]
  constructor
  · rintro ⟨y,hy⟩
    rw [radix, act_comp] at hy
    obtain ⟨a,ha⟩ := (act_right_ker (x - act (tower w) A y)).mp (by rw [map_sub, hy, sub_self])
    exact ⟨a, (classes_exact _ _).mpr ⟨y, by rw [← ha, sub_sub_cancel]⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨y,hy⟩ := (classes_exact _ _).mp ha
    refine ⟨y, ?_⟩
    rw [radix, act_comp, hy, map_sub,
      (act_right_ker _).mpr ⟨a,rfl⟩, sub_zero]

section NormalForm
variable {B : Type*} [AddCommGroup B] (w : ℕ → ℕ) (b : Terms A →+ B)
  (hb : ∀ i a, b (Finsupp.single i a) = b (Finsupp.single (i+1) (w i • a)))

include hb in
lemma move_right {i j : ℕ} (a : A) (h : i ≤ j) :
    ∃ a' : A, b (Finsupp.single i a) = b (Finsupp.single j a') := by
  induction h with
  | refl => exact ⟨_, rfl⟩
  | step h ih =>
    obtain ⟨a',ha'⟩ := ih
    exact ⟨_,ha'.trans (hb _ _)⟩

include hb in
lemma normal (x : Terms A) : ∃ i a, b x = b (Finsupp.single i a) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,0,by rw [Finsupp.single_zero]⟩
  | single i a => exact ⟨i,a,rfl⟩
  | add x y hx hy =>
    obtain ⟨i,a,ha⟩ := hx
    obtain ⟨j,c,hc⟩ := hy
    obtain ⟨u,hu⟩ := move_right w b hb a (le_max_left i j)
    obtain ⟨v,hv⟩ := move_right w b hb c (le_max_right i j)
    exact ⟨max i j, u + v, by rw [map_add,ha,hc,hu,hv,Finsupp.single_add,map_add]⟩

end NormalForm
end CondensedDeep
