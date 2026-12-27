import QuadraticFormsAndSpinorGenera.Cassels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera

namespace Cassels
open Module LinearMap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem peel_plane (B : LinearMap.BilinForm K V) (sym : ∀ v w, B v w = B w v)
    (nd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (x y : V) (xx : B x x = 0) (yy : B y y = 0) (xy : 2 * B x y = 1) :
    ∃ (S : Submodule K V) (T : V ≃ₗ[K] (S × (K × K))),
    (∀ v : S, (∀ w : S, B v w = 0) → v = 0) ∧
    ∀ v, B v v = B (T v).1 (T v).1 + (T v).2.1 * (T v).2.2 := by
  let S := (B x).ker ⊓ (B y).ker
  let f : S × (K × K) →ₗ[K] V :=
    { toFun := fun v => v.1.val + v.2.1 • x + v.2.2 • y
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]; abel
      map_smul' := by
        intros
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_add,smul_smul,
          RingHom.id_apply,smul_eq_mul] }
  have yx := (congrArg (fun t => 2*t) (sym y x)).trans xy
  have sx (v : S) : B x v.val = 0 := v.property.1
  have sy (v : S) : B y v.val = 0 := v.property.2
  have surj : Function.Surjective f := by
    intro v
    let u := v - (2 * B y v) • x - (2 * B x v) • y
    have mem : u ∈ S := by
      constructor
      · change B x u = 0
        simp only [u,map_sub,map_smul,smul_eq_mul,xx]
        linear_combination -B x v * xy
      · change B y u = 0
        simp only [u,map_sub,map_smul,smul_eq_mul,yy]
        linear_combination -B y v * yx
    refine ⟨(⟨u,mem⟩,2 * B y v,2 * B x v),?_⟩
    change u + _ + _ = _
    unfold u
    abel
  have inj : Function.Injective f := by
    intro v w h
    apply sub_eq_zero.mp
    suffices ∀ t, f t = 0 → t = 0 from this (v-w) (by rw [map_sub,h,sub_self])
    rintro ⟨z,a,b⟩ hz
    change z.val + a • x + b • y = 0 at hz
    have g := congrArg (B y) hz
    have k := congrArg (B x) hz
    simp only [map_add,map_smul,map_zero,smul_eq_mul,xx,yy,sx,sy] at g k
    have ha : a = 0 := by linear_combination 2 * g - a * yx
    have hb : b = 0 := by linear_combination 2 * k - b * xy
    subst a b
    simp only [zero_smul, add_zero] at hz
    exact Prod.ext (Subtype.ext hz) rfl
  let e := LinearEquiv.ofBijective f ⟨inj,surj⟩
  refine ⟨S,e.symm,?_,?_⟩
  · intro v hv
    apply Subtype.ext
    apply nd
    intro w
    obtain ⟨⟨z,a,b⟩,rfl⟩ := surj w
    change B v.val (z.val + a • x + b • y) = 0
    simp only [map_add,map_smul,smul_eq_mul,hv z,sym v.val x,sym v.val y,sx,sy,mul_zero,
      add_zero]
  · intro v
    obtain ⟨⟨z,a,b⟩,rfl⟩ := e.surjective v
    rw [e.symm_apply_apply]
    change B (z.val + a • x + b • y) (z.val + a • x + b • y) = B z.val z.val + a*b
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,xx,yy,sx,sy,
      sym z.val x,sym z.val y,sym y x]
    linear_combination a * b * xy

variable [NeZero (2 : K)]

theorem find_plane (B : LinearMap.BilinForm K V) (sym : ∀ v w, B v w = B w v)
    (nd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (x : V) (hx : x ≠ 0) (xx : B x x = 0) :
    ∃ y, B y y = 0 ∧ 2 * B x y = 1 := by
  obtain ⟨z,hz⟩ := not_forall.mp (mt (nd x) hx)
  let u := (2 * B x z)⁻¹ • z
  have hu : 2 * B x u = 1 := by
    have h := NeZero.ne (2:K)
    simp only [u,map_smul,smul_eq_mul]
    field_simp
  refine ⟨u - (B u u) • x,?_,?_⟩
  · simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      xx,sym u x]
    linear_combination -B u u * hu
  · simpa only [map_sub,map_smul,smul_eq_mul,xx,mul_zero,sub_zero]

def Normal (B : LinearMap.BilinForm K V) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → K)
    (T : V ≃ₗ[K] ((Fin n → K) × ((Fin m → K) × (Fin m → K)))),
    Anis b ∧ ∀ v, B v v = diag b (T v).1 + ∑ i, (T v).2.1 i * (T v).2.2 i

theorem normal_anis [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (h : ∀ v, B v v = 0 → v = 0) : Normal B := by
  let := invertibleOfNonzero (NeZero.ne (2:K))
  obtain ⟨b,⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares
    (LinearMap.BilinMap.toQuadraticMap B)
  have eq (v : V) : diag b (e.toLinearEquiv v) = B v v := by
    have t := e.map_app v
    rw [QuadraticMap.weightedSumSquares_apply] at t
    simp only [smul_eq_mul] at t
    unfold diag
    simp only [sq]
    exact t
  let : Unique ((Fin 0 → K) × (Fin 0 → K)) := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  refine ⟨_,0,b,e.toLinearEquiv.trans LinearEquiv.prodUnique.symm,?_,?_⟩
  · intro v hv
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective v
    rw [eq] at hv
    rw [h x hv,map_zero]
  · intro v
    rw [Finset.sum_of_isEmpty,add_zero]
    exact (eq v).symm

omit [NeZero (2 : K)] in
theorem normal_step {S : Submodule K V} (B : LinearMap.BilinForm K V)
    (T : V ≃ₗ[K] (S × (K × K)))
    (eq : ∀ v, B v v = B (T v).1 (T v).1 + (T v).2.1 * (T v).2.2)
    (h : Normal (B.restrict S)) : Normal B := by
  obtain ⟨n,m,b,U,hb,hu⟩ := h
  let D : (K × (Fin m → K)) ≃ₗ[K] (Fin (m+1) → K) := Fin.consLinearEquiv K (fun _ => K)
  let C := (LinearEquiv.prodProdProdComm K K K (Fin m → K) (Fin m → K)).trans
    (D.prodCongr D)
  let L := T.trans ((U.prodCongr (LinearEquiv.refl K (K × K))).trans
    ((LinearEquiv.prodAssoc K _ _ _).trans ((LinearEquiv.refl K _).prodCongr
      ((LinearEquiv.prodComm K _ _).trans C))))
  refine ⟨n,m+1,b,L,hb,?_⟩
  intro v
  have h₁ := hu (T v).1
  change B (T v).1 (T v).1 = _ at h₁
  rw [eq,h₁,Fin.sum_univ_succ]
  simp [L,C,D,Fin.consLinearEquiv]
  ring

theorem normal_exists [FiniteDimensional K V] (k : ℕ) (hk : finrank K V ≤ k)
    (B : LinearMap.BilinForm K V) (sym : ∀ v w, B v w = B w v)
    (nd : ∀ v, (∀ w, B v w = 0) → v = 0) : Normal B := by
  induction k generalizing V with
  | zero =>
    apply normal_anis
    have ht := Module.finrank_zero_iff.mp (show finrank K V = 0 by omega)
    exact fun _ _ => Subsingleton.elim _ _
  | succ k ih =>
    by_cases h : ∀ v, B v v = 0 → v = 0
    · exact normal_anis B h
    push Not at h
    obtain ⟨x,hxx,hx⟩ := h
    obtain ⟨y,yy,xy⟩ := find_plane B sym nd x hx hxx
    obtain ⟨S,T,nd',eq⟩ := peel_plane B sym nd x y hxx yy xy
    rw [T.finrank_eq,finrank_prod,finrank_prod,finrank_self] at hk
    exact normal_step B T eq (ih (by omega) (B.restrict S) (fun v w => sym v w) nd')

theorem decompose {ι : Type} [Fintype ι] (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    ∃ (ι' : Type) (_ : Fintype ι') (b : ι' → K) (m : ℕ)
      (T : (ι → K) ≃ₗ[K] ((ι' → K) × ((Fin m → K) × (Fin m → K)))),
      Anis b ∧ ∀ x, diag a x = diag b (T x).1 + ∑ i, (T x).2.1 i * (T x).2.2 i := by
  classical
  let B : LinearMap.BilinForm K (ι → K) :=
    { toFun := fun x =>
        { toFun := pair a x
          map_add' := by intros; simp [pair,mul_add,Finset.sum_add_distrib]
          map_smul' := by
            intros
            simp only [pair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        change pair a (x+y) v = pair a x v + pair a y v
        simp [pair,mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        change pair a (c • x) v = c * pair a x v
        simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have nd (x : ι → K) (h : ∀ y, B x y = 0) : x = 0 := by
    ext i
    have v : pair a x (Pi.single i 1) = 0 := h _
    simpa [pair,Pi.single_apply,ha] using v
  obtain ⟨n,m,b,T,hb,e⟩ :=
    normal_exists _ le_rfl B (fun x y => pair_comm a x y) nd
  refine ⟨Fin n,inferInstance,b,m,T,hb,fun x => ?_⟩
  rw [← pair_self]
  exact e x

end Cassels
end QuadraticFormsAndSpinorGenera
