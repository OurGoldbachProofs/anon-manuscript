import TwistCompatibility.Genus2.Minors.Parity
import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Genus2.TripleParity
open Module Submodule LinearMap
open scoped Matrix
local notation "𝔹" => ZMod 2
variable {V : Type} [AddCommGroup V] [Module 𝔹 V] [FiniteDimensional 𝔹 V]

/-- Transfer the alternating rank lemma to an arbitrary binary space. -/
theorem even_image (D : LinearMap.BilinForm 𝔹 V) (h : D.IsAlt) :
    2 ∣ finrank 𝔹 (LinearMap.range D) := by
  let b := Module.finBasis 𝔹 V
  let M := LinearMap.toMatrix b b.dualBasis D
  have hm (i j) : M i j = D (b j) (b i) := by
    simp only [M,LinearMap.toMatrix_apply,Basis.dualBasis_repr]
  have ht : Mᵀ = M := by
    ext i j
    rw [Matrix.transpose_apply,hm,hm,← h.neg_eq (b i) (b j),ZMod.neg_eq_self_mod_two]
  have he : 2 ∣ M.rank := Minors.even_rank M ht (fun i => (hm i i).trans (h _))
  have eq : M.mulVecLin.comp b.equivFun.toLinearMap =
      b.dualBasis.equivFun.toLinearMap.comp D := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix_mulVec_repr b b.dualBasis D x
  have hr := congrArg LinearMap.range eq
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr b.equivFun.surjective),
    LinearMap.range_comp] at hr
  rw [Matrix.rank,hr,← (b.dualBasis.equivFun.submoduleMap (LinearMap.range D)).finrank_eq] at he
  exact he

def sectionSpace (G A B : Submodule 𝔹 V) := G ⊓ (A ⊔ B)

variable {G A B : Submodule 𝔹 V}

theorem choose_part (G A B : Submodule 𝔹 V) :
    ∃ f : sectionSpace G A B →ₗ[𝔹] V, ∀ x, f x ∈ A ∧ x.val - f x ∈ B := by
  let S := sectionSpace G A B
  let T := A ⊔ B
  let p := (A.subtype.coprod B.subtype).codRestrict T
    (fun x => mem_sup.mpr ⟨_,x.1.property,_,x.2.property,rfl⟩)
  have hs : Function.Surjective p := by
    rintro ⟨v,hv⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hv
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
  obtain ⟨k,hk⟩ := Module.projective_lifting_property p (inclusion (show S ≤ T from inf_le_right)) hs
  refine ⟨A.subtype.comp ((LinearMap.fst _ _ _).comp k),fun x => ⟨(k x).1.property,?_⟩⟩
  have hx : (k x).1.val + (k x).2.val = x.val := congrArg Subtype.val (LinearMap.congr_fun hk x)
  change x.val - (k x).1.val ∈ B
  rw [← hx,add_sub_cancel_left]
  exact (k x).2.property

variable {H : LinearMap.BilinForm 𝔹 V}

theorem section_perp (nd : H.Nondegenerate) (sym : H.IsSymm)
    (hg : H.orthogonal G = G) (ha : H.orthogonal A = A) (hb : H.orthogonal B = B) :
    H.orthogonal (sectionSpace G A B) = G ⊔ (A ⊓ B) := by
  have e : H.orthogonal (G ⊔ (A ⊓ B)) = sectionSpace G A B := by
    rw [perpSup,hg]
    have he : H.orthogonal (A ⊔ B) = A ⊓ B := by rw [perpSup,ha,hb]
    rw [← he,LinearMap.BilinForm.orthogonal_orthogonal nd sym.isRefl,sectionSpace]
  rw [← e,LinearMap.BilinForm.orthogonal_orthogonal nd sym.isRefl]

/-- On the section use (x,y) ↦ H(y,f(x)) where x=f(x)+(x-f(x)).
The radical consists exactly of sums of the two individual intersections. -/
theorem radical (nd : H.Nondegenerate) (sym : H.IsSymm)
    (hg : H.orthogonal G = G) (ha : H.orthogonal A = A) (hb : H.orthogonal B = B)
    (f : sectionSpace G A B →ₗ[𝔹] V)
    (hf : ∀ x, f x ∈ A ∧ x.val - f x ∈ B) :
    (ker (LinearMap.BilinForm.comp H.flip f (sectionSpace G A B).subtype)).map (sectionSpace G A B).subtype =
      (G ⊓ A) ⊔ (G ⊓ B) := by
  let S := sectionSpace G A B
  have ker_iff (x : S) : x ∈ ker (LinearMap.BilinForm.comp H.flip f S.subtype) ↔ f x ∈ G ⊔ (A ⊓ B) := by
    rw [← section_perp nd sym hg ha hb,mem_ker,LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun h y hy => LinearMap.congr_fun h ⟨y,hy⟩,
      fun h => LinearMap.ext fun y => h _ y.property⟩
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,hg',c,hc,he⟩ := mem_sup.mp ((ker_iff x).mp hx)
    have h₁ : g ∈ A := by
      rw [show g = f x - c by rw [← he,add_sub_cancel_right]]
      exact A.sub_mem (hf x).1 hc.1
    have h₂ : x.val - g ∈ B := by
      rw [show x.val - g = (x.val - f x) + c by rw [← he]; abel]
      exact B.add_mem (hf x).2 hc.2
    exact mem_sup.mpr ⟨g,⟨hg',h₁⟩,x.val-g,⟨G.sub_mem x.property.1 hg',h₂⟩,add_sub_cancel _ _⟩
  intro v hv
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_sup.mp hv
  let x : S := ⟨a+b,G.add_mem ha'.1 hb'.1,mem_sup.mpr ⟨_,ha'.2,_,hb'.2,rfl⟩⟩
  refine ⟨x,(ker_iff x).mpr (mem_sup.mpr ⟨a,ha'.1,f x - a,⟨A.sub_mem (hf x).1 ha'.2,?_⟩,
    add_sub_cancel _ _⟩),rfl⟩
  have he : f x - a = b - (x.val - f x) := by change f x - a = b - (a+b-f x); abel
  rw [he]
  exact B.sub_mem hb'.2 (hf x).2


/-- A common quadratic refinement kills the diagonal term on every section. -/
theorem comparison (nd : H.Nondegenerate) (sym : H.IsSymm)
    (hg : H.orthogonal G = G) (ha : H.orthogonal A = A) (hb : H.orthogonal B = B)
    (Q : V → 𝔹) (polar : ∀ x y, Q (x+y) = Q x + Q y + H x y)
    (qg : ∀ x ∈ G, Q x = 0) (qa : ∀ x ∈ A, Q x = 0) (qb : ∀ x ∈ B, Q x = 0) :
    finrank 𝔹 (G ⊓ B : Submodule 𝔹 V) ≡
      finrank 𝔹 (G ⊓ A : Submodule 𝔹 V) +
        (finrank 𝔹 A - finrank 𝔹 (A ⊓ B : Submodule 𝔹 V)) [MOD 2] := by
  obtain ⟨f,hf⟩ := choose_part G A B
  let S := sectionSpace G A B
  let D := LinearMap.BilinForm.comp H.flip f S.subtype
  have alt : D.IsAlt := by
    intro x
    change H x.val (f x) = 0
    have hh : H (f x) (f x) = 0 := by
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp
        (ha.symm ▸ (hf x).1 : f x ∈ H.orthogonal A) _ (hf x).1
    have e := polar (x.val - f x) (f x)
    rw [sub_add_cancel,qg _ x.property.1,qb _ (hf x).2,qa _ (hf x).1,map_sub,
      LinearMap.sub_apply,hh,sub_zero,zero_add,zero_add] at e
    exact e.symm
  have even := even_image D alt
  have hdim := D.finrank_range_add_finrank_ker
  rw [← finrank_map_subtype_eq S (ker D),radical nd sym hg ha hb f hf] at hdim
  have h₁ := dimensionPerp nd G
  have h₂ := dimensionPerp nd A
  have h₃ := dimensionPerp nd (sectionSpace G A B)
  rw [hg] at h₁
  rw [ha] at h₂
  rw [section_perp nd sym hg ha hb] at h₃
  have h₄ := finrank_sup_add_finrank_inf_eq G (A ⊓ B)
  have h₅ := finrank_sup_add_finrank_inf_eq (G ⊓ A) (G ⊓ B)
  rw [show (G ⊓ A) ⊓ (G ⊓ B) = G ⊓ (A ⊓ B) by ext x; simp only [mem_inf]; tauto] at h₅
  have h₆ := Submodule.finrank_mono (show A ⊓ B ≤ A from inf_le_left)
  unfold Nat.ModEq
  omega

end TwistCompatibility.Genus2.TripleParity
