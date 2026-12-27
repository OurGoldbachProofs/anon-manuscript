import CentralSimpleAlgebrasAndCubics.CyclicNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

variable {F : Type*} [Field F]

variable {a b ω : F}

def triple (a u v w : F) : Kummer a :=
  algebraMap F _ u + algebraMap F _ v * alpha a + algebraMap F _ w * alpha a ^ 2

theorem triple_surjective (z : Kummer a) : ∃ u v w, triple a u v w = z := by
  have h : polynomial a ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) a
  let pb := AdjoinRoot.powerBasis h
  have hd : pb.dim = 3 := by
    rw [← pb.finrank]
    exact cubic_dim a
  let e := pb.basis.reindex (finCongr hd)
  have he (i : Fin 3) : e i = alpha a ^ i.val := by
    unfold e
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  refine ⟨e.repr z 0, e.repr z 1, e.repr z 2, ?_⟩
  have hz := e.sum_repr z
  rw [Fin.sum_univ_three, he, he, he] at hz
  simpa [triple, Algebra.smul_def] using hz

theorem cyclotomic_eq (hw : IsPrimitiveRoot ω 3) : ω^2 + ω + 1 = 0 := by
  have h := IsPrimitiveRoot.isRoot_cyclotomic (by decide) hw
  simpa [Polynomial.IsRoot, Polynomial.cyclotomic_three] using h

theorem cubic_product {K : Type*} [CommRing K] {r : K} (hr : r^3 = 1)
    (hr' : r^2 + r + 1 = 0) (u v w : K) :
    (u + v + w) * (u + r * v + r^2 * w) * (u + r^2 * v + r * w) =
      u^3 + v^3 + w^3 - 3*u*v*w := by
  have h : (u + r * v + r^2 * w) * (u + r^2 * v + r * w) =
      u^2 + v^2 + w^2 - u*v - u*w - v*w := by
    calc
      _ = u^2 + r^3 * (v^2 + w^2) + (r^2 + r)*(u*v+u*w) + (r^2+r^4)*v*w := by ring
      _ = _ := by
        rw [show r^4 = r by rw [show 4 = 3+1 from rfl, pow_succ, hr, one_mul], hr,
          show r^2 + r = -1 from eq_neg_of_add_eq_zero_left hr']
        ring
  rw [mul_assoc, h]
  ring

theorem norm_triple (ha : ∀ s : F, s^3 ≠ a) (hw : IsPrimitiveRoot ω 3) (u v w : F) :
    Algebra.norm F (triple a u v w) = u^3 + a*v^3 + a^2*w^3 - 3*a*u*v*w := by
  let := Fact.mk (cubic_field ha)
  let m := algebraMap F (Kummer a)
  let r := m ω
  have hr : r^3 = 1 := by rw [show r = m ω from rfl, ← map_pow, hw.pow_eq_one, map_one]
  have hr' : r^2 + r + 1 = 0 := by
    simpa [r] using congrArg m (cyclotomic_eq hw)
  have s1 : sigma a hw (triple a u v w) =
      m u + r * (m v * alpha a) + r^2 * (m w * alpha a^2) := by
    simp only [triple, map_add, map_mul, map_pow, AlgEquiv.commutes, sigma_alpha, Algebra.smul_def,
      r, m]
    ring
  have s2 : sigma a hw (sigma a hw (triple a u v w)) =
      m u + r^2 * (m v * alpha a) + r * (m w * alpha a^2) := by
    have hs : sigma a hw r = r := AlgEquiv.commutes _ _
    rw [s1]
    simp only [map_add, map_mul, map_pow, hs, show ∀ t, sigma a hw (m t) = m t from
      fun t => AlgEquiv.commutes _ _, sigma_alpha, Algebra.smul_def]
    change m u + r * (m v * (r * alpha a)) + r^2 * (m w * (r * alpha a)^2) = _
    linear_combination r * m w * alpha a^2 * hr
  apply m.injective
  rw [show m = algebraMap F (Kummer a) from rfl, norm_orbit ha hw, s2, s1]
  change (m u + m v * alpha a + m w * alpha a^2) * _ * _ = m _
  rw [cubic_product hr hr', mul_pow, mul_pow, ← pow_mul, mul_comm 2 3, pow_mul,
    show alpha a ^ 3 = m a from alpha_cube a]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  have halpha : alpha a ^ 3 = m a := alpha_cube a
  linear_combination -3 * m u * m v * m w * halpha

theorem split_iff_cubic (ha : ∀ s : F, s^3 ≠ a) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    Nonempty (Symbol a b ω ≃ₐ[F] Mat F) ↔
      ∃ u v w : F, u^3 + a*v^3 + a^2*w^3 - 3*a*u*v*w = b := by
  rw [split_iff_norm ha hb hw]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,v,w,rfl⟩ := triple_surjective z
    exact ⟨u,v,w,(norm_triple ha hw u v w).symm.trans hz⟩
  · rintro ⟨u,v,w,h⟩
    exact ⟨triple a u v w,(norm_triple ha hw u v w).trans h⟩

theorem braid_powers (a b ω : F) (j k : ℕ) :
    Y a b ω ^ j * X a b ω ^ k = ω^(j*k) • (X a b ω ^ k * Y a b ω ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, y_mul_xpow,
      smul_mul_assoc, mul_assoc, ← pow_succ', smul_smul, ← pow_add, Nat.succ_mul]

def modThree (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩

theorem reduce_power {A : Type*} [Ring A] [Algebra F A] {x : A}
    (hx : x^3 = algebraMap F _ a) (i : ℕ) :
    x^i = a^(i/3) • x^(modThree i).val := by
  rw [Algebra.smul_def, map_pow, ← hx, ← pow_mul, ← pow_add]
  exact congrArg (x^·) (Nat.div_add_mod i 3).symm

theorem word_product (a b ω : F) (i j k l : Fin 3) :
    word a b ω (i,j) * word a b ω (k,l) =
      (ω^(j.val*k.val) * a^((i.val+k.val)/3) * b^((j.val+l.val)/3)) •
        word a b ω (modThree (i.val+k.val), modThree (j.val+l.val)) := by
  simp only [word]
  rw [mul_assoc, ← mul_assoc (Y a b ω ^ _), braid_powers, smul_mul_assoc, mul_smul_comm,
    mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, reduce_power (cubeX a b ω) (i.val+k.val),
    reduce_power (cubeY a b ω) (j.val+l.val), smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_smul, mul_assoc _ (a ^ _)]

section

variable (E L : Type*) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
  [IsScalarTower F E L] (a b ω : F)

def alongTower : Extended E a b ω →ₐ[E] Extended L a b ω :=
  realize (u := X (algebraMap F L a) (algebraMap F L b) (algebraMap F L ω))
    (v := Y (algebraMap F L a) (algebraMap F L b) (algebraMap F L ω))
    (by rw [cubeX, ← IsScalarTower.algebraMap_apply F L,
       ← IsScalarTower.algebraMap_apply F E])
    (by rw [cubeY, ← IsScalarTower.algebraMap_apply F L,
       ← IsScalarTower.algebraMap_apply F E])
    (by rw [braid, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul])

theorem extend_tower :
    ((alongTower E L a b ω).restrictScalars F).comp (extend E a b ω) = extend L a b ω := by
  apply hom_ext
  · rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, extend_X, extend_X]
    exact realize_X _ _ _
  · rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, extend_Y, extend_Y]
    exact realize_Y _ _ _

end

end Cyclic
end CentralSimpleAlgebrasAndCubics
end
