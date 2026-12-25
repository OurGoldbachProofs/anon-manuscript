import CondensedAnalytic.LiquidTheory.LightExt

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

/-- The discrete object, with its actual sheaf of locally constant sections. -/
abbrev disc (A : Type) [AddCommGroup A] : LightCondAb :=
  (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ A)

variable {A : Type} [AddCommGroup A]
local notation "Fr" => LiquidNullSequence.Free
local notation "N∞" => LiquidNullSequence.Seq

def readLC (T : LightProfinite.{0}) : (Fr T ⟶ disc A) ≃+ LocallyConstant T A :=
  freeSectionEquiv T (disc A)

lemma readLC_pull {X Y : LightProfinite.{0}} (g : X ⟶ Y) (f : Fr Y ⟶ disc A) (x : X) :
    readLC X (freeProfinite.map g ≫ f) x = readLC Y f (g x) := by
  exact congrArg (fun v : (disc A).obj.obj (Opposite.op X) => (show LocallyConstant X A from v) x)
    (freeSectionEquiv_natural g f)

lemma zeroTail {T : Type} [TopologicalSpace T] [CompactSpace T]
    (f : LocallyConstant (T × N∞) A) (h : ∀ t, f (t, OnePoint.infty) = 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t, f (t, OnePoint.some n) = 0 := by
  classical
  let χ : A → ℤ := fun a => if a = 0 then 0 else 1
  obtain ⟨N, hN⟩ := DerivedCondensed.Examples.locallyConstant_natUnionInfty_uniform_tail
    (f.map χ) (fun t => by change χ (f _) = _; simp [χ, h])
  refine ⟨N, fun n hn t => ?_⟩
  have ht : χ (f (t, OnePoint.some n)) = 0 := hN n hn t
  simpa [χ] using ht

variable {T : LightProfinite.{0}}

def readFamily (f : P ⊗ Fr T ⟶ disc A) : LocallyConstant (T × N∞) A :=
  LocallyConstant.comap ⟨Prod.swap, continuous_swap⟩
    (readLC (N∞ ⊗ T) (sectionProjection T ≫ f))

lemma readFamily_infty (f : P ⊗ Fr T ⟶ disc A) (t : T) :
    readFamily f (t, OnePoint.infty) = 0 := by
  have h := readLC_pull (point OnePoint.infty ▷ T) (sectionProjection T ≫ f) (PUnit.unit, t)
  rw [← Category.assoc, projection_zero, zero_comp, map_zero] at h
  exact h.symm

lemma family_ext {f g : P ⊗ Fr T ⟶ disc A}
    (h : ∀ (t : T) (n : ℕ), readFamily f (t, OnePoint.some n) =
      readFamily g (t, OnePoint.some n)) : f = g := by
  apply (cancel_epi (sectionProjection T)).mp
  apply (readLC (N∞ ⊗ T)).injective
  apply LocallyConstant.ext
  rintro ⟨x,t⟩
  change readFamily f (t,x) = readFamily g (t,x)
  induction x using OnePoint.rec with
  | infty => rw [readFamily_infty, readFamily_infty]
  | coe n => exact h t n

lemma read_diff (f : P ⊗ Fr T ⟶ disc A) (t : T) (n : ℕ) :
    readFamily ((difference ▷ Fr T) ≫ f) (t, OnePoint.some n) =
    readFamily f (t, OnePoint.some n) - readFamily f (t, OnePoint.some (n+1)) := by
  change readLC _ (sectionProjection T ≫ (difference ▷ Fr T) ≫ f) (OnePoint.some n, t) = _
  rw [← Category.assoc, projection_difference, Preadditive.sub_comp, Category.assoc, map_sub]
  exact congrArg (readFamily f (t, OnePoint.some n) - ·)
    (readLC_pull (step ▷ T) (sectionProjection T ≫ f) (OnePoint.some n, t))

lemma family_solve (N : ℕ) (f : P ⊗ Fr T ⟶ disc A)
    (h : ∀ n : ℕ, N ≤ n → ∀ t, readFamily f (t, OnePoint.some n) = 0) :
    ∃ g, (difference ▷ Fr T) ≫ g = f := by
  induction N generalizing f with
  | zero =>
    refine ⟨0, ?_⟩
    rw [comp_zero]
    apply family_ext
    intro t n
    rw [h n (Nat.zero_le _) t]
    change readLC (A := A) _ (sectionProjection T ≫ 0) (OnePoint.some n,t) = 0
    rw [comp_zero, map_zero]
    rfl
  | succ N ih =>
    obtain ⟨g,hg⟩ := ih ((shift ▷ Fr T) ≫ f) (by
      intro n hn t
      change readLC _ (sectionProjection T ≫ (shift ▷ Fr T) ≫ f) (OnePoint.some n, t) = _
      rw [← Category.assoc, projection_shift, Category.assoc]
      exact (readLC_pull (step ▷ T) (sectionProjection T ≫ f) (OnePoint.some n, t)).trans
        (h (n+1) (Nat.succ_le_succ hn) t))
    refine ⟨f + g, ?_⟩
    rw [Preadditive.comp_add, hg]
    let F := tensorRight (Fr T)
    let : F.Additive := tensorFreeAdditive T
    change F.map (𝟙 P - shift) ≫ f + F.map shift ≫ f = _
    rw [F.map_sub, F.map_id, Preadditive.sub_comp, Category.id_comp, sub_add_cancel]

theorem disc_solid (A : Type) [AddCommGroup A] : IsLightSolid (disc A) := by
  apply iso_pre_of_points difference
  intro T
  constructor
  · intro f g e
    obtain ⟨N,hN⟩ := zeroTail (readFamily f) (readFamily_infty f)
    obtain ⟨K,hK⟩ := zeroTail (readFamily g) (readFamily_infty g)
    apply family_ext
    intro t n
    have hh (i : ℕ) : readFamily f (t, OnePoint.some i) - readFamily g (t, OnePoint.some i) =
        readFamily f (t, OnePoint.some (i+1)) - readFamily g (t, OnePoint.some (i+1)) := by
      have hd := congrArg (fun u => readFamily u (t, OnePoint.some i)) e
      change readFamily ((difference ▷ Fr T) ≫ f) _ =
        readFamily ((difference ▷ Fr T) ≫ g) _ at hd
      rw [read_diff, read_diff] at hd
      rw [sub_eq_sub_iff_add_eq_add] at hd ⊢
      simpa only [add_comm] using hd
    have eq (k : ℕ) : readFamily f (t, OnePoint.some n) - readFamily g (t, OnePoint.some n) =
        readFamily f (t, OnePoint.some (n+k)) - readFamily g (t, OnePoint.some (n+k)) := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih.trans (hh (n+k))
    apply sub_eq_zero.mp
    rw [eq (N+K), hN _ (by omega), hK _ (by omega), sub_self]
  · intro f
    obtain ⟨N,hN⟩ := zeroTail (readFamily f) (readFamily_infty f)
    exact family_solve N f hN

theorem ext_prodZ_discrete_zero (A : Type) [AddCommGroup A] (m : ℕ) (hm : 1 ≤ m) :
    Subsingleton (Ext.{0} ProdZ (disc A) m) := by
  cases m with
  | zero => omega
  | succ n => exact prod_ext (disc_solid A) n

end CondensedDeep
