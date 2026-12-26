import SelmerDescent.Summand
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Planes
open Module LinearMap Intervals Flags Marked Summand
noncomputable section
local notation "Sub" => Submodule F
local notation "P" => F × F
variable (X : Space)

def embed (x y : X.carrier) : P →ₗ[F] X.carrier :=
  (fst F F F).smulRight x + (snd F F F).smulRight y

lemma embed_apply (x y : X.carrier) (p : P) : embed X x y p = p.1 • x + p.2 • y := rfl

lemma embed_pair {x y : X.carrier} (hxy : X.B x y = 1) (p q : P) :
    X.B (embed X x y p) (embed X x y q) = plane p q := by
  simp [embed_apply,map_add,X.alt x,X.alt y,Cocycle.symmetry X.B X.alt y x,hxy,plane,wedge,mul_comm,add_comm]

lemma axis_lag : plane.orthogonal axis = axis := by
  apply (Submodule.eq_of_le_of_finrank_eq iso_axis ?_).symm
  rw [BilinForm.finrank_orthogonal nd_plane,dim_axis,dim_plane]

def one (S : Sub P) : Space :=
  ⟨P,plane,S,axis,alt_plane,nd_plane,axis_lag⟩

def other : Sub P := (⊥ : Sub F).prod (⊤ : Sub F)
lemma other_lag : plane.orthogonal other = other := by
  ext x
  rw [BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    exact ⟨show x.1 = 0 by simpa [plane,wedge] using h (0,1) ⟨rfl,Submodule.mem_top⟩,Submodule.mem_top⟩
  intro h y hy
  simp [plane,wedge,show x.1 = 0 from h.1,show y.1 = 0 from hy.1]

lemma axis_in (x y : X.carrier) (W : Sub X.carrier) (h : x ∈ W)
    (p : P) (hp : p ∈ axis) : embed X x y p ∈ W := by
  rw [embed_apply,show p.2 = 0 from hp.2,zero_smul,add_zero]
  exact W.smul_mem _ h

lemma other_in (x y : X.carrier) (W : Sub X.carrier) (h : y ∈ W)
    (p : P) (hp : p ∈ other) : embed X x y p ∈ W := by
  rw [embed_apply,show p.1 = 0 from hp.1,zero_smul,zero_add]
  exact W.smul_mem _ h

lemma partner (W : Sub X.carrier) (x : X.carrier) (hx : x ∉ X.B.orthogonal W) :
    ∃ y ∈ W, X.B x y = 1 := by
  rw [BilinForm.mem_orthogonal_iff] at hx
  push Not at hx
  obtain ⟨y,hy,h⟩ := hx
  exact ⟨y,hy,(Cocycle.symmetry X.B X.alt x y).trans
    (((by decide : ∀ v : F, v = 0 ∨ v = 1) _).resolve_left h)⟩

lemma common (pos : h X ≠ 0) : ∃ Z, Iso (plus (one axis) Z) X := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show X.A ⊓ R X ≠ ⊥ by intro e; apply pos; rw [h,e,finrank_bot])
  obtain ⟨y,_,he⟩ := partner X ⊤ x (by rw [BilinForm.orthogonal_top_eq_bot X.nd]; exact nz)
  have b : Block (one axis) X (embed X x y) :=
    ⟨embed_pair X he,axis_in X _ _ X.K hx.2.1,
      by change ∀ u ∈ plane.orthogonal axis, _; rw [axis_lag]; exact axis_in X _ _ _ hx.2.2,
      axis_in X _ _ _ hx.1⟩
  exact ⟨_,extract _ _ _ b⟩

lemma opposite (pos : h X < d X) : ∃ Z, Iso (plus (one other) Z) X := by
  have e : ¬ R X ≤ X.A := by
    intro l
    have eq : h X = d X := by rw [h,inf_eq_right.mpr l]; rfl
    omega
  obtain ⟨y,hy,hout⟩ := IsConcreteLE.not_le_iff_exists.mp e
  obtain ⟨x,hx,he⟩ := partner X X.A y (by rwa [X.lag])
  have b : Block (one other) X (embed X x y) :=
    ⟨embed_pair X ((Cocycle.symmetry X.B X.alt _ _).trans he),other_in X _ _ _ hy.1,
      by change ∀ u ∈ plane.orthogonal other, _; rw [other_lag]; exact other_in X _ _ _ hy.2,
      axis_in X _ _ _ hx⟩
  exact ⟨_,extract _ _ _ b⟩

lemma inside (pos : h X < j X) : ∃ Z, Iso (plus (one ⊤) Z) X := by
  have e : ¬ X.A ⊓ X.K ≤ C X := by
    intro l
    have q : X.A ⊓ X.K ≤ X.A ⊓ R X := le_inf inf_le_left (le_inf inf_le_right l)
    exact (not_le.mpr pos) (Submodule.finrank_mono q)
  obtain ⟨x,hx,hout⟩ := IsConcreteLE.not_le_iff_exists.mp e
  obtain ⟨y,hy,he⟩ := partner X X.K x hout
  have b : Block (one ⊤) X (embed X x y) := by
    refine ⟨embed_pair X he,?_,?_,axis_in X _ _ _ hx.1⟩
    · intro p _
      exact X.K.add_mem (X.K.smul_mem _ hx.2) (X.K.smul_mem _ hy)
    change ∀ u ∈ plane.orthogonal ⊤, _
    rw [BilinForm.orthogonal_top_eq_bot nd_plane]
    intro u hu
    change embed X x y u ∈ C X
    rw [show u = 0 from hu,map_zero]
    exact Submodule.zero_mem _
  exact ⟨_,extract _ _ _ b⟩

lemma outside (pos : h X < j' X) : ∃ Z, Iso (plus (one ⊥) Z) X := by
  have e : ¬ X.A ⊓ C X ≤ X.K := by
    intro l
    have q : X.A ⊓ C X ≤ X.A ⊓ R X := le_inf inf_le_left (le_inf l inf_le_right)
    exact (not_le.mpr pos) (Submodule.finrank_mono q)
  obtain ⟨x,hx,hout⟩ := IsConcreteLE.not_le_iff_exists.mp e
  obtain ⟨y,hy,he⟩ := partner X (C X) x (by rwa [orth_C])
  have b : Block (one ⊥) X (embed X x y) := by
    refine ⟨embed_pair X he,?_,?_,axis_in X _ _ _ hx.1⟩
    · intro p hp
      have z : p = 0 := hp
      change embed X x y (p : P) ∈ X.K
      rw [z]
      change embed X x y (0 : P) ∈ X.K
      rw [map_zero]
      exact Submodule.zero_mem _
    intro p _
    exact (C X).add_mem ((C X).smul_mem _ hx.2) ((C X).smul_mem _ hy)
  exact ⟨_,extract _ _ _ b⟩

end
end SelmerDescent.Planes
