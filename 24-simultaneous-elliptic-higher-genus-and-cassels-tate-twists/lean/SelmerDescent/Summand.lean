import SelmerDescent.Marked
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Summand
open Module LinearMap Intervals Flags Marked
noncomputable section
local notation "Sub" => Submodule F
variable (X Y : Space) (f : X.carrier →ₗ[F] Y.carrier)

structure Block : Prop where
  symp : ∀ u v, Y.B (f u) (f v) = X.B u v
  left : ∀ x ∈ X.K, f x ∈ Y.K
  right : ∀ x ∈ C X, f x ∈ C Y
  middle : ∀ x ∈ X.A, f x ∈ Y.A

def rest := Y.B.orthogonal (range f)
def glue := f.coprod (rest X Y f).subtype

lemma rest_mem (z : Y.carrier) : z ∈ rest X Y f ↔ ∀ x, Y.B (f x) z = 0 := by
  rw [rest,BilinForm.mem_orthogonal_iff]
  exact ⟨fun h x => h _ ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

lemma onto (b : Block X Y f) : Function.Bijective (glue X Y f) := by
  have dis : Disjoint (range f) (rest X Y f) := by
    apply disjoint_iff.mpr
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have eq := X.nd.2 x fun y => (b.symp y x).symm.trans ((rest_mem X Y f _).mp hx y)
    rw [eq,map_zero]
    exact Submodule.zero_mem _
  constructor
  · rw [← ker_eq_bot]
    apply eq_bot_iff.mpr
    rintro ⟨x,z⟩ h
    change f x + z.val = 0 at h
    have hz : f x ∈ rest X Y f := by rw [eq_neg_of_add_eq_zero_left h]; exact Submodule.neg_mem _ z.property
    have hx := X.nd.2 x fun y => (b.symp y x).symm.trans ((rest_mem X Y f _).mp hz y)
    rw [hx,map_zero,zero_add] at h
    exact Prod.ext hx (Subtype.ext h)
  intro y
  have co : IsCompl (range f) (rest X Y f) :=
    (BilinForm.isCompl_orthogonal_iff_disjoint (reflB Y)).mpr dis
  obtain ⟨_,⟨x,rfl⟩,z,hz,h⟩ := Submodule.mem_sup.mp
    (show y ∈ range f ⊔ rest X Y f by rw [co.sup_eq_top]; exact Submodule.mem_top)
  exact ⟨(x,⟨z,hz⟩),h⟩

lemma project (b : Block X Y f) (U : Sub X.carrier) (W : Sub Y.carrier)
    (p : ∀ x ∈ U, f x ∈ W) (q : ∀ x ∈ X.B.orthogonal U, f x ∈ Y.B.orthogonal W)
    (x : X.carrier) (z : rest X Y f) :
    f x + z.val ∈ W ↔ x ∈ U ∧ z.val ∈ W := by
  refine ⟨fun h => ?_,fun h => W.add_mem (p _ h.1) h.2⟩
  have hx : x ∈ U := by
    rw [← BilinForm.orthogonal_orthogonal X.nd (reflB X) U]
    apply BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    have a := BilinForm.mem_orthogonal_iff.mp (q u hu) _ h
    rwa [Cocycle.symmetry Y.B Y.alt,map_add,b.symp,(rest_mem X Y f _).mp z.property,add_zero] at a
  exact ⟨hx,by simpa using W.sub_mem h (p x hx)⟩

lemma project_A (b : Block X Y f) (x : X.carrier) (z : rest X Y f) :
    f x + z.val ∈ Y.A ↔ x ∈ X.A ∧ z.val ∈ Y.A :=
  project X Y f b X.A Y.A b.middle (by rw [X.lag,Y.lag]; exact b.middle) x z

lemma rest_nd (b : Block X Y f) : (Y.B.restrict (rest X Y f)).Nondegenerate := by
  have a (x : rest X Y f) (hx : ∀ y : rest X Y f, Y.B x.val y.val = 0) : x = 0 := by
    apply Subtype.ext
    apply Y.nd.1 x.val
    intro y
    obtain ⟨⟨u,z⟩,rfl⟩ := (onto X Y f b).2 y
    change Y.B x.val (f u + z.val) = 0
    rw [map_add,Cocycle.symmetry Y.B Y.alt x.val (f u),(rest_mem X Y f _).mp x.property,hx,zero_add]
  exact ⟨a,fun x hx => a x fun y => (Cocycle.symmetry Y.B Y.alt x.val y.val).trans (hx y)⟩

def complement (b : Block X Y f) : Space where
  carrier := rest X Y f
  B := Y.B.restrict (rest X Y f)
  K := Y.K.comap (rest X Y f).subtype
  A := Y.A.comap (rest X Y f).subtype
  alt x := Y.alt x.val
  nd := rest_nd X Y f b
  lag := by
    ext z
    rw [BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      change z.val ∈ Y.A
      rw [← Y.lag,BilinForm.mem_orthogonal_iff]
      intro y hy
      obtain ⟨⟨x,w⟩,rfl⟩ := (onto X Y f b).2 y
      change Y.B (f x + w.val) z.val = 0
      rw [map_add,LinearMap.add_apply,(rest_mem X Y f _).mp z.property,zero_add]
      exact h w ((project_A X Y f b x w).mp hy).2
    intro hz y hy
    exact BilinForm.mem_orthogonal_iff.mp (show z.val ∈ Y.B.orthogonal Y.A by rw [Y.lag]; exact hz) y.val hy

theorem extract (b : Block X Y f) : Iso (plus X (complement X Y f b)) Y := by
  refine ⟨LinearEquiv.ofBijective (glue X Y f) (onto X Y f b),?_,
    fun x => (project X Y f b X.K Y.K b.left b.right x.1 x.2),
    fun x => project_A X Y f b x.1 x.2⟩
  rintro ⟨x,z⟩ ⟨y,w⟩
  change Y.B (f x + z.val) (f y + w.val) = X.B x y + Y.B z.val w.val
  rw [map_add Y.B,LinearMap.add_apply,map_add,map_add,b.symp,(rest_mem X Y f _).mp w.property,
    Cocycle.symmetry Y.B Y.alt z.val (f y),(rest_mem X Y f _).mp z.property,add_zero,zero_add]

end
end SelmerDescent.Summand
