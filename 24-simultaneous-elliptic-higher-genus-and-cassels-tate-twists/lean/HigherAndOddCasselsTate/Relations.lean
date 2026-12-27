import HigherAndOddCasselsTate.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
open LinearMap Module
variable {K S V U W : Type} [Field K]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

namespace Isogeny

/-- Take S to be the first isogeny space, V the full space and U
the dual isogeny space. The last map is the dual-side self pairing. -/
theorem dimension (i : S →ₗ[K] V) (j : V →ₗ[K] U) (b : LinearMap.BilinForm K U)
    (middle : range i = ker j) (last : range j = ker b) :
    finrank K V + finrank K (ker i) + rk b = finrank K S + finrank K U := by
  have x := i.finrank_range_add_finrank_ker
  have y := j.finrank_range_add_finrank_ker
  have z := b.finrank_range_add_finrank_ker
  rw [middle] at x
  rw [last] at y
  unfold rk
  omega

omit [FiniteDimensional K S] [FiniteDimensional K V] in
theorem restriction (i : S →ₗ[K] V) (C : LinearMap.BilinForm K V) (x : S) :
    x ∈ ker (C.compl₁₂ i i) ↔ ∀ y ∈ range i, C (i x) y = 0 := by
  constructor
  · rintro h _ ⟨y,rfl⟩
    exact DFunLike.congr_fun (mem_ker.mp h) y
  exact fun h => mem_ker.mpr (LinearMap.ext fun y => h _ ⟨y,rfl⟩)

theorem full_from_one_side (i : S →ₗ[K] V) (C : LinearMap.BilinForm K V)
    (onto : Function.Surjective i) : rk (C.compl₁₂ i i) = rk C := by
  let f := i.domRestrict (ker (C.compl₁₂ i i))
  have r : range f = ker C := by
    ext y
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact mem_ker.mpr (LinearMap.ext fun z =>
        (restriction i C x).mp hx z (by rw [range_eq_top.mpr onto]; trivial))
    intro h
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨⟨x,(restriction i C x).mpr fun z _ => DFunLike.congr_fun (mem_ker.mp h) z⟩,rfl⟩
  have sub : ker i ≤ ker (C.compl₁₂ i i) := fun x hx =>
    (restriction i C x).mpr fun _ _ => by rw [mem_ker.mp hx,map_zero]; rfl
  let e : ker f ≃ₗ[K] ker i :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,sub x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have a := f.finrank_range_add_finrank_ker
  rw [r,e.finrank_eq] at a
  have b := i.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto,finrank_top] at b
  have c := C.finrank_range_add_finrank_ker
  have d := (C.compl₁₂ i i).finrank_range_add_finrank_ker
  unfold rk
  omega

end Isogeny

namespace Growth
lemma plus {R A B : Type} [Field R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [FiniteDimensional R A] [FiniteDimensional R B] :
    finrank R (A × B) = finrank R A + finrank R B := Module.finrank_prod

/-- The evaluation may have a kernel on the old radical. In particular
one extra free direction can survive every inertia step. -/
theorem residual (C : LinearMap.BilinForm K V) (D : LinearMap.BilinForm K U)
    (e : V →ₗ[K] U) (p : W →ₗ[K] V) (B : LinearMap.BilinForm K W)
    (alt : Alt C) (reg : Function.Injective D) (sur : Function.Surjective p)
    (cover : ∀ y, ∃ x ∈ ker C, e x = y)
    (law : ∀ x y, B x y = C (p x) (p y) + D (e (p x)) (e (p y))) :
    rk B = rk C + finrank K U ∧
    finrank K (ker B) + finrank K U = finrank K (ker C) + finrank K (ker p) := by
  have q : ∀ x, x ∈ ker B ↔ p x ∈ ker C ∧ e (p x) = 0 := by
    intro x
    constructor
    · intro h
      have z (y : W) : C (p x) (p y) + D (e (p x)) (e (p y)) = 0 :=
        (law x y).symm.trans (DFunLike.congr_fun (mem_ker.mp h) y)
      have eq : e (p x) = 0 := by
        apply reg
        rw [map_zero]
        apply LinearMap.ext
        intro y
        obtain ⟨v,hv,rfl⟩ := cover y
        obtain ⟨w,rfl⟩ := sur v
        have t : C (p w) (p x) = 0 := DFunLike.congr_fun (mem_ker.mp hv) _
        simpa [swap_zero C alt t] using z w
      refine ⟨mem_ker.mpr (LinearMap.ext fun v => ?_),eq⟩
      obtain ⟨y,rfl⟩ := sur v
      simpa [eq] using z y
    rintro ⟨a,b⟩
    exact mem_ker.mpr (LinearMap.ext fun y => by simp [law,b,mem_ker.mp a])
  let F := LinearMap.prod (LinearMap.comp C p) (e.comp p)
  have k : ker F = ker B := by
    ext x
    simp [q,F]
  have r : range F = (range C).prod ⊤ := by
    ext ⟨c,u⟩
    constructor
    · rintro ⟨x,h⟩
      exact ⟨⟨p x,congrArg Prod.fst h⟩,Submodule.mem_top⟩
    rintro ⟨⟨x,rfl⟩,_⟩
    obtain ⟨v,hv,ev⟩ := cover (u-e x)
    obtain ⟨w,hw⟩ := sur (v+x)
    exact ⟨w,by simp [F,hw,ev,mem_ker.mp hv]⟩
  have a := F.finrank_range_add_finrank_ker
  let equiv : ↥((range C).prod (⊤ : Submodule K U)) ≃ₗ[K] (range C × U) :=
    { toFun := fun x => (⟨x.val.1,x.property.1⟩,x.val.2)
      invFun := fun x => ⟨(x.1.val,x.2),x.1.property,Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [k,r,equiv.finrank_eq] at a
  have prod : finrank K (range C × U) = finrank K (range C) + finrank K U :=
    plus (R := K) (A := ↥(range C)) (B := U)
  rw [prod] at a
  have b := B.finrank_range_add_finrank_ker
  have c := p.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur,finrank_top] at c
  have d := C.finrank_range_add_finrank_ker
  unfold rk
  omega

end Growth

end HigherAndOddCasselsTate
