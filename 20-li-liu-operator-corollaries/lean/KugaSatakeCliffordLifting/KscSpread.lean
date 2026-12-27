import KugaSatakeCliffordLifting.KscInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

variable {B : Type*} [TopologicalSpace B] {C : ℕ → Type*} [∀ d, TopologicalSpace (C d)]
  {Z H : B → Type*} {cl : ∀ b, Z b → H b} {target : ∀ b, H b}
  (A : CycleAtlas B C Z H cl target)

def locus (d : ℕ) : Set B := A.base d '' {t : C d | cl _ (A.cycle d t) = target _}

theorem locusClosed (d : ℕ) : IsClosed (locus A d) := A.properImage d _ (A.specialize d)

def bounded (D : ℕ) : Set B := ⋃ d : Fin (D+1), locus A d.val

theorem boundedClosed (D : ℕ) : IsClosed (bounded A D) :=
  isClosed_iUnion_of_finite (fun _ => locusClosed A _)

theorem specializeBound (D : ℕ) (b : B) (hb : b ∈ closure (bounded A D)) :
    ∃ d ≤ D, ∃ t : C d, A.base d t = b ∧ cl _ (A.cycle d t) = target _ := by
  rw [(boundedClosed A D).closure_eq] at hb
  obtain ⟨d,t,ht,he⟩ := Set.mem_iUnion.mp hb
  exact ⟨d.val,Nat.le_of_lt_succ d.isLt,t,he,ht⟩

theorem spread (D : ℕ) {U : Set B} (hu : Dense U) (hz : U ⊆ bounded A D) (b : B) :
    ∃ z : Z b, cl b z = target b := by
  obtain ⟨d,_,t,rfl,ht⟩ := specializeBound A D b (closure_mono hz (hu b))
  exact ⟨_,ht⟩

theorem denseReduction {P : Type*} (R : Reductions P B C Z H cl target A)
    (D : ℕ) (S : Set P) (dense : Dense (R.point '' S)) (cost : ∀ p ∈ S, R.cost p ≤ D)
    (b : B) : ∃ z : Z b, cl b z = target b := by
  refine spread A D dense ?_ b
  rintro _ ⟨p,hp,rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨R.cost p,Nat.lt_succ_of_le (cost p hp)⟩,
    R.parameter p,R.classEq p,R.liesOver p⟩

theorem infiniteReduction {P : Type*} (R : Reductions P B C Z H cl target A)
    (finiteFibres : ∀ U : Set B, IsClosed U → U ≠ Set.univ → (R.point ⁻¹' U).Finite)
    (D : ℕ) (S : Set P) (hs : S.Infinite) (cost : ∀ p ∈ S, R.cost p ≤ D)
    (b : B) : ∃ z : Z b, cl b z = target b := by
  refine denseReduction A R D S ?_ cost b
  rw [dense_iff_closure_eq]
  by_contra e
  exact hs ((finiteFibres _ isClosed_closure e).subset fun p hp =>
    subset_closure (Set.mem_image_of_mem _ hp))

theorem noUniformBound {P : Type*} (R : Reductions P B C Z H cl target A)
    (dense : DenseRange R.point) (b : B) (miss : ∀ z : Z b, cl b z ≠ target b)
    (D : ℕ) : ∃ p, D < R.cost p := by
  by_contra! h
  obtain ⟨z,hz⟩ := denseReduction A R D Set.univ (by rw [Set.image_univ]; exact dense)
    (fun p _ => h p) b
  exact miss z hz

theorem properSection {P : Type*} [TopologicalSpace P] [Nonempty P] :
    ¬DenseRange (fun p : P => (p,(0 : ℝ))) := by
  intro dense
  have hc : IsClosed {x : P × ℝ | x.2 = 0} := isClosed_eq continuous_snd continuous_const
  have h := closure_minimal (s := Set.range (fun p : P => (p,(0 : ℝ))))
    (t := {x : P × ℝ | x.2 = 0}) (by rintro _ ⟨p,rfl⟩; rfl) hc
  exact one_ne_zero (α := ℝ) (h (dense (Classical.arbitrary P,1)))

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

theorem coverRetract (f : DoubleCover V W) :
    ((2 : ℚ)⁻¹ • f.push).comp f.pull = LinearMap.id := by
  ext x
  simp [f.degree]

theorem coverImage (f : DoubleCover V W) (y : W) :
    y ∈ LinearMap.range f.pull ↔ f.deck y = y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact f.invariant x
  · intro h
    exact ⟨(2 : ℚ)⁻¹ • f.push y, by rw [map_smul, f.orbit, h, ← two_smul ℚ, inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]⟩

end KugaSatakeCliffordLifting
