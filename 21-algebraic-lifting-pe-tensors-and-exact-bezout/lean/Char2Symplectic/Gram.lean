import Char2Symplectic.Observation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ} (B : V →ₗ[K] V →ₗ[K] K)

def FirstMoment (A : End K V) (v : V) (e : K) (n : ℕ) : Prop :=
  (∀ u w, B (A u) w = B u (A w) + e * B u w) ∧
  (∀ j : ℕ, j < n → B v ((A^j) v) = 0) ∧ B v ((A^n) v) ≠ 0

theorem initialTriangle (A : End K V) (v : V) (e : K)
    (h : FirstMoment B A v e n) (i j : ℕ) (bound : i+j ≤ n) :
    B ((A^i) v) ((A^j) v) = B v ((A^(i+j)) v) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' A i,mul_apply_eq_comp,h.1,ih j (by omega),h.2.1 _ (by omega),
        mul_zero,add_zero,← mul_apply_eq_comp,← pow_succ',ih (j+1) (by omega)]
    rw [show i+1+j = i+(j+1) by omega]

/-- Test a linear combination against the opposite antidiagonal entry
of its last nonzero coefficient. -/
theorem gramKernel (A : End K V) (v : V) (e : K) (h : FirstMoment B A v e n)
    (c : Fin (n+1) → K)
    (kill : ∀ i : Fin (n+1), B ((A^i.val) v) (orbitMap (n+1) A v c) = 0) :
    c = 0 := by
  classical
  by_contra bad
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  have ne : s.Nonempty := by
    by_contra no
    apply bad
    funext j
    exact by_contra fun h' => no ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩
  obtain ⟨j,hj,top⟩ := Finset.exists_max_image s Fin.val ne
  have nz := (Finset.mem_filter.mp hj).2
  let i : Fin (n+1) := ⟨n-j.val,by omega⟩
  have eq : i.val+j.val = n := by dsimp [i]; omega
  have p := kill i
  simp only [orbitMap,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul] at p
  rw [Finset.sum_eq_single j] at p
  · rw [initialTriangle B A v e h _ _ eq.le,eq] at p
    exact mul_ne_zero nz h.2.2 p
  · intro k _ diff
    by_cases z : c k = 0
    · rw [z,zero_mul]
    have le := top k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
    have lt : i.val+k.val < n := by omega
    rw [initialTriangle B A v e h _ _ lt.le,h.2.1 _ lt,mul_zero]
  · simp

theorem gramDecompose (A D : End K V) (v w : V) (e : K)
    (a : FirstMoment B A v e n)
    (cross : ∀ i j : ℕ, B ((A^i) v) ((D^j) w) = 0)
    (c d : Fin (n+1) → K) (x : V) (orth : ∀ i : ℕ, B ((A^i) v) x = 0)
    (eq : orbitMap (n+1) A v c + orbitMap (n+1) D w d = x) : c = 0 := by
  apply gramKernel B A v e a
  intro i
  have z := orth i.val
  rw [← eq,map_add] at z
  have p : B ((A^i.val) v) (orbitMap (n+1) D w d) = 0 := by
    simp [orbitMap,map_sum,cross]
  rwa [p,add_zero] at z

/-- Two orthogonal half-dimensional Krylov families with the indicated
first moments leave no room for a nonzero third input. -/
theorem noThirdInput [FiniteDimensional K V]
    (dim : finrank K V = n+1+(n+1)) (A D : End K V) (v w x : V) (e f : K)
    (a : FirstMoment B A v e n) (b : FirstMoment B D w f n)
    (sym : ∀ u z, B u z = B z u)
    (cross : ∀ i j : ℕ, B ((A^i) v) ((D^j) w) = 0)
    (av : ∀ i : ℕ, B ((A^i) v) x = 0)
    (bw : ∀ j : ℕ, B ((D^j) w) x = 0) : x = 0 := by
  let L := (orbitMap (n+1) A v).coprod (orbitMap (n+1) D w)
  have rev (i j : ℕ) : B ((D^i) w) ((A^j) v) = 0 := (sym ..).trans (cross j i)
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨c,d⟩ eq
    change orbitMap (n+1) A v c + orbitMap (n+1) D w d = 0 at eq
    exact Prod.ext (gramDecompose B A D v w e a cross c d 0 (by simp) eq)
      (gramDecompose B D A w v f b rev d c 0 (by simp) ((add_comm ..).trans eq))
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod,dim]
      simp)).mp inj
  obtain ⟨⟨c,d⟩,eq⟩ := sur x
  change orbitMap (n+1) A v c + orbitMap (n+1) D w d = x at eq
  have z := gramDecompose B A D v w e a cross c d x av eq
  have t := gramDecompose B D A w v f b rev d c x bw ((add_comm ..).trans eq)
  rw [z,t,map_zero,map_zero,zero_add] at eq
  exact eq.symm

end Char2Symplectic.Spectrum

namespace Char2Symplectic.Spectrum
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On an eigenvector, the mixed coefficient is incompatible with
a second common eigenvalue and the first-order compression identity. -/
theorem mixedNoLine (N J L : End K V) (v : V) (nv : v ≠ 0)
    (eigen : N v = 0) (first : N (L v) = 0)
    (mixed : N (L (J v)) + L (J (N v)) = v) (b : K) : J v ≠ b • v := by
  intro h
  rw [eigen,map_zero,map_zero,h,map_smul,map_smul,first,smul_zero,zero_add] at mixed
  exact nv mixed.symm

/-- Clearing the constant and the translated leading terms leaves
a nonzero fourth-degree drop at the last repeated-root candidate. -/
theorem degreeJump [CharP K 2] (t e a c b : K) :
    let s := t^2+e*t
    (s^4+a*s^2+c)*(s^4+b)+t^16 =
      a*t^12+(a*e^2)*t^10+(e^8+b+c+a*e^4)*t^8
      + a*e^6*t^6 +
      ((c+b)*e^4+a*b)*t^4 + a*b*e^2*t^2+c*b := by
  dsimp only
  have sq (x y : K) : (x+y)^2 = x^2+y^2 := by
    rw [add_sq,show (2 : K) = 0 from CharTwo.two_eq_zero,zero_mul,zero_mul,add_zero]
  have f (x y : K) : (x+y)^4 = x^4+y^4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,sq,sq,← pow_mul,← pow_mul]
  rw [f,sq]
  ring_nf
  simp [CharTwo.two_eq_zero]

end Char2Symplectic.Spectrum
