import AllGenusPrimeTwist.OddCluster

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! An even-cut block with unit leading coefficient. I,J are the independent
spaces of edges of each colour, after imposing the relations at unmarked vertices.
The two maps D and E read the pairings with the respective edges. -/
namespace AllGenusPrimeTwist.Cluster
open Module LinearMap

variable {F V I J : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup I] [Module F I] [AddCommGroup J] [Module F J]
    (D : V →ₗ[F] I) (E : V →ₗ[F] J)
    (A : I →ₗ[F] V) (B : J →ₗ[F] V)

def param (T : J →ₗ[F] J) : ker D × I →ₗ[F] V × V :=
  let u := (ker D).subtype.comp (LinearMap.fst F (ker D) I)
  u.prod (A.comp (LinearMap.snd ..) + B.comp (T.comp (E.comp u)))

def endpoint (T : J →ₗ[F] J) := LinearMap.range (param D E A B T)

theorem endpoint_iff (T : J →ₗ[F] J) (u v : V) :
    (u,v) ∈ endpoint D E A B T ↔ D u = 0 ∧ ∃ x, v = A x + B (T (E u)) := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    have e : (a.val,A b + B (T (E a.val))) = (u,v) := h
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨a.property,b,rfl⟩
  rintro ⟨h,b,rfl⟩
  exact ⟨(⟨u,h⟩,b),rfl⟩

theorem meet (S : I →ₗ[F] I) (T : J →ₗ[F] J)
    (sep : ∀ a b, A a = B b → a = 0) (u v : V) :
    (u,v) ∈ endpoint D E A B T ⊓ endpoint E D B A S ↔
    D u = 0 ∧ E u = 0 ∧ v = 0 := by
  rw [Submodule.mem_inf,endpoint_iff,endpoint_iff]
  constructor
  · rintro ⟨⟨hd,a,ha⟩,he,b,hb⟩
    rw [he,map_zero,map_zero,add_zero] at ha
    rw [hd,map_zero,map_zero,add_zero] at hb
    rw [sep a b (ha.symm.trans hb),map_zero] at ha
    exact ⟨hd,he,ha⟩
  rintro ⟨hd,he,rfl⟩
  exact ⟨⟨hd,0,by simp [he]⟩,he,0,by simp [hd]⟩

variable [FiniteDimensional F V] [FiniteDimensional F I] [FiniteDimensional F J]

omit [FiniteDimensional F J] in
theorem endpoint_dimension (T : J →ₗ[F] J) (hd : Function.Surjective D)
    (ha : Function.Injective A) :
    finrank F (endpoint D E A B T) = finrank F V := by
  have inj : Function.Injective (param D E A B T) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have e : (a.val,A b + B (T (E a.val))) = (c.val,A d + B (T (E c.val))) := h
    rw [Prod.mk.injEq] at e
    have he := Subtype.ext e.1
    subst c
    rw [ha (add_right_cancel e.2)]
  have h := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd,finrank_top,add_comm] at h
  rw [endpoint,LinearMap.finrank_range_of_inj inj,finrank_prod,h]

theorem distance (S : I →ₗ[F] I) (T : J →ₗ[F] J)
    (sep : ∀ a b, A a = B b → a = 0) (surj : Function.Surjective (D.prod E)) :
    finrank F (endpoint D E A B T ⊓ endpoint E D B A S : Submodule F (V × V)) +
      (finrank F I + finrank F J) = finrank F V := by
  let f := (LinearMap.inl F V V).comp (ker (D.prod E)).subtype
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg Prod.fst h
  have eq : endpoint D E A B T ⊓ endpoint E D B A S = LinearMap.range f := by
    ext ⟨u,v⟩
    rw [meet D E A B S T sep]
    constructor
    · rintro ⟨hd,he,rfl⟩
      exact ⟨⟨u,Prod.ext hd he⟩,rfl⟩
    rintro ⟨a,h⟩
    change (a.val,(0:V)) = (u,v) at h
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have h0 : (D a.val,E a.val) = (0,0) := a.property
    exact ⟨congrArg Prod.fst h0,congrArg Prod.snd h0,rfl⟩
  have h := (D.prod E).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_prod,add_comm] at h
  rw [eq,LinearMap.finrank_range_of_inj inj,h]

omit [FiniteDimensional F V] in
theorem full_meet (N G : V →ₗ[F] V) (hn : ∀ x, N (N x) = 0)
    (u v : V) (h0 : u = G v) (h1 : u = G v + (v + N v)) : u = 0 ∧ v = 0 := by
  have e : v + N v = 0 := add_left_cancel (by rw [← h1,← h0,add_zero])
  have z := congrArg N e
  rw [map_add,hn,add_zero,map_zero] at z
  rw [z,add_zero] at e
  exact ⟨by rw [h0,e,map_zero],e⟩

end AllGenusPrimeTwist.Cluster
