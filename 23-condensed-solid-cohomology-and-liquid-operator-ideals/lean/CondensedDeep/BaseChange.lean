import CondensedDeep.Arithmetic

/-! Extension groups for arbitrary discrete coefficients.
These are ordinary tensor products of abelian groups. -/
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
namespace CondensedDeep

variable {w : ℕ → ℕ} {k : Prop} {A B G : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]

def respects (w : ℕ → ℕ) (k : Prop) (u : Terms A →+ B) : Prop :=
  (∀ i a, u (Finsupp.single i a) = u (Finsupp.single (i+1) (w i • a))) ∧
    (k → ∀ a, u (Finsupp.single 0 a) = 0)

def universal (w : ℕ → ℕ) (k : Prop) (u : Terms A →+ B) : Prop :=
  Function.Surjective u ∧ respects w k u ∧
    ∀ {X : Type} [AddCommGroup X] (v : Terms A →+ X), respects w k v → u.ker ≤ v.ker

lemma shift_kernel {X : Type} [AddCommGroup X] (hw : ∀ i, 2 ≤ w i)
    {v : Terms A →+ X} (h : respects w k v) :
    (classes (tower_mono hw) A).ker ≤ v.ker := by
  intro x hx
  obtain ⟨y,rfl⟩ := (classes_exact _ x).mp hx
  change v (act (tower w) A y) = 0
  clear hx
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | single i a => rw [act_tower_single,map_sub,← h.1 i a,sub_self]
  | add y z hy hz => rw [map_add,map_add,hy,hz,add_zero]

lemma tower_universal (hw : ∀ i, 2 ≤ w i) (A : Type) [AddCommGroup A] :
    universal w False (classes (tower_mono hw) A) :=
  ⟨classes_onto _, ⟨classes_move hw,False.elim⟩, fun _ h => shift_kernel hw h⟩

lemma reduced_universal (hw : ∀ i, 2 ≤ w i) (A : Type) [AddCommGroup A] :
    universal w True (reduced hw A) := by
  refine ⟨reduced_onto hw, ⟨?_,?_⟩,?_⟩
  · intro i a
    apply sub_eq_zero.mp
    rw [← map_sub,reduced_exact]
    refine ⟨0,?_⟩
    rw [Finsupp.single_zero,sub_zero,map_sub,classes_move hw i a,sub_self]
  · intro _ a
    exact (reduced_exact hw _).mpr ⟨a,by rw [sub_self,map_zero]⟩
  · intro X _ v h x hx
    obtain ⟨a,ha⟩ := (reduced_exact hw x).mp hx
    have hv : v (x - Finsupp.single 0 a) = 0 := shift_kernel hw h ha
    rwa [map_sub,h.2 trivial,sub_zero] at hv

lemma lift_respecting {u : Terms A →+ B} (hu : universal w k u)
    (v : Terms A →+ G) (hv : respects w k v) :
    ∃ g : B →+ G, ∀ a, g (u a) = v a := by
  let r := Function.surjInv hu.1
  have hr : Function.RightInverse r u := Function.rightInverse_surjInv hu.1
  exact ⟨u.liftOfRightInverse r hr ⟨v,hu.2.2 v hv⟩,
    fun _ => AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩

lemma forward_coeff {z : Terms ℤ →+ G} {u : Terms A →+ B}
    (hz : universal w k z) (hu : universal w k u) :
    ∃ f : B →+ G ⊗[ℤ] A, ∀ i a, f (u (Finsupp.single i a)) = z (Finsupp.single i 1) ⊗ₜ[ℤ] a := by
  let v := Finsupp.liftAddHom (fun i => (TensorProduct.mk ℤ G A
    (z (Finsupp.single i 1))).toAddMonoidHom)
  have hv (i : ℕ) (a : A) : v (Finsupp.single i a) = z (Finsupp.single i 1) ⊗ₜ[ℤ] a := by
    unfold v
    rw [Finsupp.liftAddHom_apply_single]
    rfl
  have ht : respects w k v := by
    constructor
    · intro i a
      rw [hv,hv,hz.2.1.1 i 1, ← Finsupp.smul_single, map_nsmul, TensorProduct.smul_tmul]
    · intro hk a
      rw [hv,hz.2.1.2 hk,TensorProduct.zero_tmul]
  obtain ⟨f,hf⟩ := lift_respecting hu v ht
  exact ⟨f,fun i a => (hf _).trans (hv i a)⟩

lemma reverse_coeff {z : Terms ℤ →+ G} {u : Terms A →+ B}
    (hz : universal w k z) (hu : universal w k u) :
    ∃ g : G ⊗[ℤ] A →+ B, ∀ i a, g (z (Finsupp.single i 1) ⊗ₜ[ℤ] a) = u (Finsupp.single i a) := by
  let v := Finsupp.liftAddHom (fun i => zmultiplesHom (A →+ B) (u.comp (Finsupp.singleAddHom i)))
  have hv (i : ℕ) (n : ℤ) (a : A) : v (Finsupp.single i n) a = u (Finsupp.single i (n • a)) := by
    unfold v
    rw [Finsupp.liftAddHom_apply_single,zmultiplesHom_apply,AddMonoidHom.smul_apply,
      ← map_zsmul]
    rfl
  have ht : respects w k v := by
    constructor
    · intro i n
      apply AddMonoidHom.ext
      intro a
      rw [hv,hv,hu.2.1.1 i,nsmul_eq_mul,mul_smul,natCast_zsmul]
    · intro hk n
      apply AddMonoidHom.ext
      intro a
      rw [hv,hu.2.1.2 hk]
      rfl
  obtain ⟨b,hb⟩ := lift_respecting hz v ht
  have he (n : ℤ) (x : G) (a : A) : b (n • x) a = b x (n • a) := by
    rw [map_zsmul,AddMonoidHom.smul_apply,map_zsmul]
  refine ⟨TensorProduct.liftAddHom b he,?_⟩
  intro i a
  rw [TensorProduct.liftAddHom_tmul,hb,hv,one_smul]

end CondensedDeep
