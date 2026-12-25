import CondensedAnalytic.OperatorIdeals.C3Strata

/-! Counting skew-adjoint extensions by recording the entries above the diagonal
on an arbitrary linear complement. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Geometry
open Module LinearMap
variable {p r : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  {B : LinearMap.BilinForm (ZMod p) E}

def family (B : LinearMap.BilinForm (ZMod p) E) : Submodule (ZMod p) (E →ₗ[ZMod p] E) where
  carrier := {A | Skew B A}
  add_mem' := by
    intro x y hx hy a b
    change Skew B x at hx
    change Skew B y at hy
    simp only [LinearMap.add_apply,map_add,hx a b,hy a b,neg_add]
  zero_mem' := by intro a b; simp
  smul_mem' := by
    intro c x hx a b
    change Skew B x at hx
    simp only [LinearMap.smul_apply,map_smul,hx a b,smul_neg]

abbrev Pairs (r : ℕ) := {z : Fin r × Fin r // z.1 < z.2}
def upperMatrix (f : Pairs r → ZMod p) : Matrix (Fin r) (Fin r) (ZMod p) :=
  Matrix.of fun i j => if h : i < j then f ⟨(i,j),h⟩ else 0

lemma pair_count (hr : r ≤ 7) : Nat.card (Pairs r) = r.choose 2 := by
  rw [Nat.card_eq_fintype_card]
  interval_cases r <;> decide

lemma diag (hp : 3 ≤ p) (A : family B) (x) : B (A.val x) x = 0 := by
  have he : (2:ZMod p) ≠ 0 := by
    have hh := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    simpa using hh
  exact (mul_eq_zero.mp (show 2*B (A.val x) x = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (A.property x x))).resolve_left he

variable [Fintype E]

instance finite_family (B : LinearMap.BilinForm (ZMod p) E) : Finite (family B) :=
  Finite.of_injective (fun A : family B => (A.val : E → E))
    (fun _ _ he => Subtype.ext (LinearMap.ext (congrFun he)))

def write (b : Basis (Fin r) (ZMod p) E) (hb : B.Nondegenerate)
    (f : Pairs r → ZMod p) : family B :=
  let D := LinearMap.BilinForm.toMatrix b |>.symm (upperMatrix f)
  ⟨(B.toDual hb).symm.toLinearMap.comp (D - D.flip),by
    intro x y
    change B ((B.toDual hb).symm ((D-D.flip) x)) y = -B ((B.toDual hb).symm ((D-D.flip) y)) x
    rw [LinearMap.BilinForm.apply_toDual_symm_apply,LinearMap.BilinForm.apply_toDual_symm_apply]
    simp⟩

lemma read_write (b : Basis (Fin r) (ZMod p) E) (hb : B.Nondegenerate)
    (f : Pairs r → ZMod p) (z : Pairs r) :
    B ((write b hb f).val (b z.val.1)) (b z.val.2) = f z := by
  let D := (LinearMap.BilinForm.toMatrix b).symm (upperMatrix f)
  have he (i j) : D (b i) (b j) = upperMatrix f i j := by
    rw [← LinearMap.BilinForm.toMatrix_apply]
    exact congrArg (fun M : Matrix _ _ _ => M i j)
      ((LinearMap.BilinForm.toMatrix b).apply_symm_apply (upperMatrix f))
  change B ((B.toDual hb).symm ((D - D.flip) (b z.val.1))) (b z.val.2) = _
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  change D (b z.val.1) (b z.val.2) - D (b z.val.2) (b z.val.1) = _
  rw [he,he]
  simp [upperMatrix,z.property,not_lt.mpr z.property.le]

lemma family_card (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 7) :
    p^21 ≤ Nat.card (family B) := by
  let b := finBasisOfFinrankEq _ _ hd
  have hh : Function.Injective (write b hb) := by
    intro f g he
    ext z
    rw [← read_write b hb f,← read_write b hb g,he]
  have ht := Nat.card_le_card_of_injective _ hh
  rw [Nat.card_fun,pair_count le_rfl,show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at ht
  exact ht

lemma extension_inj (hp : 3 ≤ p) (hb : B.Nondegenerate)
    {W V : Submodule (ZMod p) E} (hv : IsCompl W V)
    (b : Basis (Fin r) (ZMod p) V) (A D : family B)
    (hw : ∀ x ∈ W, A.val x = D.val x)
    (he : ∀ z : Pairs r, B (A.val (b z.val.1)) (b z.val.2) =
      B (D.val (b z.val.1)) (b z.val.2)) : A = D := by
  have hu (i j : Fin r) : B (A.val (b i)) (b j) = B (D.val (b i)) (b j) := by
    rcases lt_trichotomy i j with h|h|h
    · exact he ⟨(i,j),h⟩
    · subst j
      rw [diag hp,diag hp]
    rw [A.property,D.property]
    exact congrArg Neg.neg (he ⟨(j,i),h⟩)
  let form (T : family B) := LinearMap.BilinForm.comp B (T.val.comp V.subtype) V.subtype
  have hform : form A = form D := by
    apply b.ext
    intro i
    apply b.ext
    exact hu i
  apply Subtype.ext
  ext x
  apply (B.toDual hb).injective
  ext y
  obtain ⟨x₁,hx₁,x₂,hx₂,rfl⟩ := Submodule.mem_sup.mp (hv.sup_eq_top.symm ▸
    (Submodule.mem_top (R := ZMod p) (x := x)) : x ∈ W ⊔ V)
  obtain ⟨y₁,hy₁,y₂,hy₂,rfl⟩ := Submodule.mem_sup.mp (hv.sup_eq_top.symm ▸
    (Submodule.mem_top (R := ZMod p) (x := y)) : y ∈ W ⊔ V)
  have hf : B (A.val x₂) y₂ = B (D.val x₂) y₂ :=
    congrArg (fun F : LinearMap.BilinForm (ZMod p) V => F ⟨x₂,hx₂⟩ ⟨y₂,hy₂⟩) hform
  change B (A.val (x₁+x₂)) (y₁+y₂) = B (D.val (x₁+x₂)) (y₁+y₂)
  simp only [map_add,LinearMap.add_apply,hw x₁ hx₁,hf,A.property x₂ y₁,D.property x₂ y₁,hw y₁ hy₁]

lemma extension_bound (hp : 3 ≤ p) (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 7)
    (W : Submodule (ZMod p) E) (c : ZMod p) :
    Nat.card {A : family B // ∀ x ∈ W, A.val x = c • x} ≤ p ^ ((7-finrank (ZMod p) W).choose 2) := by
  obtain ⟨V,hv⟩ := W.exists_isCompl
  have he := Submodule.finrank_add_eq_of_isCompl hv
  have hr : finrank (ZMod p) V = 7 - finrank (ZMod p) W := by omega
  let b := finBasisOfFinrankEq _ _ hr
  let f (A : {A : family B // ∀ x ∈ W, A.val x = c • x}) (z : Pairs (7-finrank (ZMod p) W)) :=
    B (A.val.val (b z.val.1)) (b z.val.2)
  have hi : Function.Injective f := by
    intro A D h
    exact Subtype.ext (extension_inj hp hb hv b _ _ (fun x hx =>
      (A.property x hx).trans (D.property x hx).symm) (congrFun h))
  have ht := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fun,pair_count (Nat.sub_le _ _),show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at ht
  exact ht

end CondensedAnalytic.OperatorIdeals.Geometry
