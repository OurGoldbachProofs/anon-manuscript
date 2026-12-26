import SelmerDescent.Graph
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Classification
open Module LinearMap Intervals Flags Marked Planes SelmerDescent.Graph
noncomputable section

variable (X Y : Space)

lemma zero_space (hx : n X = 0) (x : X.carrier) : x = 0 := by
  have a := dim X
  have e : (⊤ : Submodule F X.carrier) = ⊥ :=
    (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_top,finrank_bot,a,hx])).symm
  exact show x ∈ (⊥ : Submodule F X.carrier) from e ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule F X.carrier))

lemma zero_iso (hx : n X = 0) (hy : n Y = 0) : Iso X Y := by
  let f := LinearEquiv.ofFinrankEq X.carrier Y.carrier (R := F) (by rw [dim,dim,hx,hy])
  refine ⟨f,fun u v => ?_,fun u => ?_,fun u => ?_⟩ <;> rw [zero_space X hx u,map_zero] <;> simp

lemma same_piece (m : n X ≠ 0) (eq : stats X = stats Y) :
    ∃ T U V, n T ≠ 0 ∧ Iso (plus T U) X ∧ Iso (plus T V) Y := by
  simp only [stats,Prod.mk.injEq] at eq
  have a := balance X
  have b := balance Y
  have unit (S : Submodule F (F × F)) : n (one S) ≠ 0 := by
    change finrank F axis ≠ 0
    rw [dim_axis]; decide
  by_cases e : h X ≠ 0
  · obtain ⟨U,u⟩ := common X e
    obtain ⟨V,v⟩ := common Y (by omega)
    exact ⟨_,U,V,unit _,u,v⟩
  by_cases l : h X < d X
  · obtain ⟨U,u⟩ := opposite X l
    obtain ⟨V,v⟩ := opposite Y (by omega)
    exact ⟨_,U,V,unit _,u,v⟩
  by_cases r : h X < j X
  · obtain ⟨U,u⟩ := inside X r
    obtain ⟨V,v⟩ := inside Y (by omega)
    exact ⟨_,U,V,unit _,u,v⟩
  by_cases s : h X < j' X
  · obtain ⟨U,u⟩ := outside X s
    obtain ⟨V,v⟩ := outside Y (by omega)
    exact ⟨_,U,V,unit _,u,v⟩
  obtain ⟨U,u⟩ := mixed X (by omega) (by omega)
  obtain ⟨V,v⟩ := mixed Y (by omega) (by omega)
  exact ⟨_,U,V,by change finrank F diag ≠ 0; rw [diag_dim]; decide,u,v⟩

theorem classify (X Y : Space) (a : stats X = stats Y) : Iso X Y := by
  by_cases e : n X = 0
  · exact zero_iso X Y e ((congrArg Prod.fst a).symm.trans e)
  obtain ⟨T,U,V,t,u,v⟩ := same_piece X Y e a
  have u' := invariant _ _ u
  have v' := invariant _ _ v
  rw [plus_stats] at u' v'
  have b : stats U = stats V := by
    have w := (u'.trans a).trans v'.symm
    simpa only [stats,Prod.mk.injEq,add_right_inj] using w
  have c := classify U V b
  exact iso_trans _ _ _ (iso_symm _ _ u) (iso_trans _ _ _ (add_iso T _ _ c) v)
termination_by n X
decreasing_by
  rw [plus_stats] at u'
  have : n T + n U = n X := congrArg Prod.fst u'
  omega

lemma axis_stats : stats (one axis) = (1,1,1,1,1) := by
  unfold stats n k d j h R C one
  rw [axis_lag,inf_idem,inf_idem,dim_axis]

lemma other_stats : stats (one other) = (1,1,1,0,0) := by
  have a : finrank F other = 1 := by rw [other,prod_dim,finrank_bot,finrank_top,finrank_self]
  have b : finrank F ↥(axis ⊓ other) = 0 := by
    rw [axis,other,Submodule.prod_inf_prod,prod_dim,top_inf_eq,bot_inf_eq,finrank_bot]
  unfold stats n k d j h R C one
  rw [other_lag,inf_idem,dim_axis,a,b]

lemma full_stats : stats (one ⊤) = (1,2,0,1,0) := by
  unfold stats n k d j h R C one
  rw [BilinForm.orthogonal_top_eq_bot nd_plane,inf_top_eq,top_inf_eq,inf_bot_eq,
    finrank_bot,finrank_top,dim_plane,dim_axis]

lemma empty_stats : stats (one ⊥) = (1,0,0,0,0) := by
  unfold stats n k d j h R C one
  rw [bot_inf_eq,inf_bot_eq,finrank_bot,dim_axis]

def origin : Space where
  carrier := Vec 0
  B := 0
  K := ⊥
  A := ⊥
  alt _ := rfl
  nd := ⟨fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩
  lag := by
    ext x
    rw [Subsingleton.elim x 0]
    simp

lemma origin_stats : stats origin = (0,0,0,0,0) := by
  unfold stats n k d j h R C origin
  rw [bot_inf_eq,bot_inf_eq,finrank_bot]

lemma construct (a u v w t : ℕ) :
    ∃ X, stats X = (a+u+v+w+2*t,a+u+2*v+2*t,a+u,a+v,a) := by
  by_cases s : a ≠ 0
  · obtain ⟨D,e⟩ := construct (a-1) u v w t
    refine ⟨plus (one axis) D,?_⟩
    rw [plus_stats]
    have q := axis_stats
    simp only [stats,Prod.mk.injEq] at e q ⊢
    omega
  by_cases i : u ≠ 0
  · obtain ⟨D,e⟩ := construct a (u-1) v w t
    refine ⟨plus (one other) D,?_⟩
    rw [plus_stats]
    have q := other_stats
    simp only [stats,Prod.mk.injEq] at e q ⊢
    omega
  by_cases l : v ≠ 0
  · obtain ⟨D,e⟩ := construct a u (v-1) w t
    refine ⟨plus (one ⊤) D,?_⟩
    rw [plus_stats]
    have q := full_stats
    simp only [stats,Prod.mk.injEq] at e q ⊢
    omega
  by_cases r : w ≠ 0
  · obtain ⟨D,e⟩ := construct a u v (w-1) t
    refine ⟨plus (one ⊥) D,?_⟩
    rw [plus_stats]
    have q := empty_stats
    simp only [stats,Prod.mk.injEq] at e q ⊢
    omega
  by_cases p : t ≠ 0
  · obtain ⟨D,e⟩ := construct a u v w (t-1)
    refine ⟨plus graph D,?_⟩
    rw [plus_stats]
    have q := graph_stats
    simp only [stats,Prod.mk.injEq] at e q ⊢
    omega
  exact ⟨origin,origin_stats.trans (by simp only [Prod.mk.injEq]; omega)⟩
termination_by a+u+v+w+t
decreasing_by all_goals omega

theorem realizes_iff (N D b c H t : ℕ) : (∃ X, label X N D b c H t) ↔ Legal N D b c H t := by
  constructor
  · rintro ⟨X,hx⟩
    obtain ⟨b',c',t',g,e⟩ := exists_label X
    unfold Legal at *
    unfold label at hx e
    omega
  intro q
  obtain ⟨X,e⟩ := construct H (D-H) (b-t) (c-t) t
  have h₁ := balance X
  refine ⟨X,?_⟩
  simp only [stats,Prod.mk.injEq] at e
  unfold Legal at q
  unfold label
  omega

theorem orbit_iff {N D b c H t N' D' b' c' H' t' : ℕ}
    (a : label X N D b c H t) (a' : label Y N' D' b' c' H' t') :
    Iso X Y ↔ (N,D,b,c,H,t) = (N',D',b',c',H',t') := by
  unfold label at a a'
  have u := balance X
  have v := balance Y
  constructor
  · intro m
    have eq := invariant _ _ m
    simp only [stats,Prod.mk.injEq] at eq ⊢
    omega
  intro eq
  apply classify
  simp only [stats,Prod.mk.injEq] at eq ⊢
  omega

end
end SelmerDescent.Classification
