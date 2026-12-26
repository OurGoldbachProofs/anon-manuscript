import SelmerDescent.Planes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Graph
open Module LinearMap Intervals Flags Marked Summand Planes
noncomputable section
local notation "Sub" => Submodule F
local notation "P" => F × F
variable (X : Space)

def diag := range ((LinearMap.id (R := F) (M := P)).prod LinearMap.id)
lemma diag_dim : finrank F diag = 2 := by
  have inj : Function.Injective ((LinearMap.id (R := F) (M := P)).prod LinearMap.id) :=
    fun _ _ h => congrArg Prod.fst h
  exact (finrank_range_of_inj inj).trans dim_plane

def horizontal := (⊤ : Sub P).prod (⊥ : Sub P)
def graph : Space where
  carrier := P × P
  B := orthSum plane plane
  K := horizontal
  A := diag
  alt x := by rw [Flags.sum_apply,alt_plane _,alt_plane _,zero_add]
  nd := sum_nd nd_plane nd_plane
  lag := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      apply BilinForm.mem_orthogonal_iff.mpr
      rintro _ ⟨y,rfl⟩
      exact twice (plane y x)
    rw [BilinForm.finrank_orthogonal (sum_nd nd_plane nd_plane),diag_dim,finrank_prod,dim_plane]

lemma diagonal_lift (hj : j X = 0) (x : X.carrier) :
    ∃ z ∈ C X, x + z ∈ X.A := by
  have e : C X ⊔ X.A = ⊤ := by
    have a := BilinForm.finrank_orthogonal X.nd (C X ⊔ X.A)
    rw [orth_join,orth_C,X.lag,inf_comm,dim] at a
    change finrank F ↥(X.A ⊓ X.K) = 0 at hj
    have b := (C X ⊔ X.A).finrank_le
    rw [dim] at b
    exact Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top,dim]; omega)
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ C X ⊔ X.A by rw [e]; exact Submodule.mem_top)
  exact ⟨-z,(C X).neg_mem hz,by simpa using hy⟩

lemma in_plane (x y : X.carrier) (W : Sub X.carrier) (hx : x ∈ W) (hy : y ∈ W)
    (p : P) : embed X x y p ∈ W := W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)

lemma mixed (hj : j X = 0) (hk : d X < k X) : ∃ Z, Iso (plus graph Z) X := by
  have out : ¬ X.K ≤ C X := by
    intro l
    have eq : d X = k X := by rw [d,R,inf_eq_left.mpr l]; rfl
    omega
  obtain ⟨x,hx,hout⟩ := IsConcreteLE.not_le_iff_exists.mp out
  obtain ⟨y,hy,hxy⟩ := partner X X.K x hout
  obtain ⟨z,hz,hxz⟩ := diagonal_lift X hj x
  obtain ⟨w,hw,hyw⟩ := diagonal_lift X hj y
  have ort (a b : X.carrier) (ha : a ∈ X.K) (hb : b ∈ C X) : X.B a b = 0 :=
    BilinForm.mem_orthogonal_iff.mp hb a ha
  have hzw : X.B z w = 1 := by
    have e := BilinForm.mem_orthogonal_iff.mp (show y+w ∈ X.B.orthogonal X.A by rwa [X.lag]) _ hxz
    rw [map_add X.B,LinearMap.add_apply,map_add,map_add,hxy,ort _ _ hx hw,
      Cocycle.symmetry X.B X.alt z y,ort _ _ hy hz,add_zero,zero_add] at e
    exact (add_left_cancel (e.trans (twice 1).symm))
  let f := (embed X x y).coprod (embed X z w)
  have l := in_plane X x y X.K hx hy
  have r := in_plane X z w (C X) hz hw
  have b : Block graph X f := by
    constructor
    · intro u v
      change X.B ((embed X x y) u.1 + (embed X z w) u.2)
        ((embed X x y) v.1 + (embed X z w) v.2) = plane u.1 v.1 + plane u.2 v.2
      rw [map_add X.B,LinearMap.add_apply,map_add,map_add,embed_pair X hxy,embed_pair X hzw,
        ort _ _ (l _) (r _),Cocycle.symmetry X.B X.alt (embed X z w _) (embed X x y _),
        ort _ _ (l _) (r _),add_zero,zero_add]
    · intro u hu
      change (embed X x y) u.1 + (embed X z w) u.2 ∈ X.K
      rw [show u.2 = (0 : P) from hu.2,map_zero,add_zero]
      exact l _
    · intro u hu
      have v : u.1 = (0 : P) := nd_plane.2 u.1 fun a => by
        have eq : plane a u.1 + plane 0 u.2 = 0 :=
          BilinForm.mem_orthogonal_iff.mp hu (a,0) ⟨Submodule.mem_top,rfl⟩
        simpa using eq
      change (embed X x y) u.1 + (embed X z w) u.2 ∈ C X
      rw [v,map_zero,zero_add]
      exact r _
    rintro _ ⟨u,rfl⟩
    change embed X x y u + embed X z w u ∈ X.A
    rw [embed_apply,embed_apply,add_add_add_comm,← smul_add,← smul_add]
    exact X.A.add_mem (X.A.smul_mem _ hxz) (X.A.smul_mem _ hyw)
  exact ⟨_,extract _ _ _ b⟩

lemma graph_stats : stats graph = (2,2,0,0,0) := by
  have i : diag ⊓ horizontal = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have z : x = 0 := hx.2
    rw [z,map_zero]
    exact Submodule.zero_mem _
  have a : horizontal ⊓ (orthSum plane plane).orthogonal horizontal = ⊥ := by
    rw [horizontal,sum_orth,BilinForm.orthogonal_top_eq_bot nd_plane,
      Submodule.prod_inf_prod,top_inf_eq,bot_inf_eq]
    ext u
    simp [Prod.ext_iff]
  unfold stats n k d j h R C graph
  rw [a,i,inf_bot_eq,finrank_bot,diag_dim,horizontal,prod_dim,finrank_top,finrank_bot,dim_plane]

end
end SelmerDescent.Graph
