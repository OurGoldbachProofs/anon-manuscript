import ZariskiCancellationCharZeroDimThree.ZczHBase
import ZariskiCancellationCharZeroDimThree.ZczENaturality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k K : Type} [Field k] [Field K]

/-- Read a solution of the defining equation over a new ground field. -/
def changePoint (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R]
    (g : A k →+* R) : A K →ₐ[K] R :=
  mkA K (S := R) (g (x k)) (g (y k)) (g (z k)) (g (t k)) (by
    simpa only [map_mul, map_pow, map_add] using congrArg g (rel k))

@[simp] theorem changePoint_x {R : Type} [CommRing R] [Algebra K R] (g : A k →+* R) :
    changePoint K g (x K) = g (x k) := mkA_x K _ _ _ _ _

@[simp] theorem changePoint_y {R : Type} [CommRing R] [Algebra K R] (g : A k →+* R) :
    changePoint K g (y K) = g (y k) := mkA_y K _ _ _ _ _

@[simp] theorem changePoint_z {R : Type} [CommRing R] [Algebra K R] (g : A k →+* R) :
    changePoint K g (z K) = g (z k) := mkA_z K _ _ _ _ _

@[simp] theorem changePoint_t {R : Type} [CommRing R] [Algebra K R] (g : A k →+* R) :
    changePoint K g (t K) = g (t k) := mkA_t K _ _ _ _ _

/-- Coefficient extension along a field homomorphism. -/
def changeField (u : k →+* K) : A k →+* A K :=
  let _ := ((algebraMap K (A K)).comp u).toAlgebra
  (changePoint k (RingHom.id (A K))).toRingHom

theorem changeField_scalar (u : k →+* K) (c : k) :
    changeField u (algebraMap k (A k) c) = algebraMap K (A K) (u c) := by
  let _ := ((algebraMap K (A K)).comp u).toAlgebra
  exact (changePoint k (RingHom.id (A K))).commutes c

@[simp] theorem changeField_x (u : k →+* K) : changeField u (x k) = x K := by
  let _ := ((algebraMap K (A K)).comp u).toAlgebra
  exact changePoint_x (K := k) (RingHom.id (A K))

@[simp] theorem changeField_y (u : k →+* K) : changeField u (y k) = y K := by
  let _ := ((algebraMap K (A K)).comp u).toAlgebra
  exact changePoint_y (K := k) (RingHom.id (A K))

@[simp] theorem changeField_z (u : k →+* K) : changeField u (z k) = z K := by
  let _ := ((algebraMap K (A K)).comp u).toAlgebra
  exact changePoint_z (K := k) (RingHom.id (A K))

@[simp] theorem changeField_t (u : k →+* K) : changeField u (t k) = t K := by
  let _ := ((algebraMap K (A K)).comp u).toAlgebra
  exact changePoint_t (K := k) (RingHom.id (A K))

def changeAction (u : k →+* K) (φ : A k →ₐ[k] Polynomial (A k)) : A K →ₐ[K] Polynomial (A K) :=
  changePoint K (R := Polynomial (A K)) ((Polynomial.mapRingHom (changeField u)).comp φ.toRingHom)

theorem changeAction_apply (u : k →+* K) (φ : A k →ₐ[k] Polynomial (A k)) (a : A k) :
    changeAction u φ (changeField u a) = (φ a).map (changeField u) := by
  change changeAction u φ (changeField u a) =
    ((Polynomial.mapRingHom (changeField u)).comp φ.toRingHom) a
  apply inductionA k (fun b => changeAction u φ (changeField u b) =
    ((Polynomial.mapRingHom (changeField u)).comp φ.toRingHom) b) _ _ _ _ _ _ _ a
  · intro c
    rw [changeField_scalar, AlgHom.commutes]
    change _ = (φ (algebraMap k (A k) c)).map (changeField u)
    rw [AlgHom.commutes]
    change _ = (Polynomial.C (algebraMap k (A k) c)).map (changeField u)
    rw [Polynomial.map_C, changeField_scalar]
    rfl
  · rw [changeField_x, changeAction, changePoint_x]
  · rw [changeField_y, changeAction, changePoint_y]
  · rw [changeField_z, changeAction, changePoint_z]
  · rw [changeField_t, changeAction, changePoint_t]
  · intro a b ha hb
    rw [map_add, map_add, map_add, ha, hb]
  · intro a b ha hb
    rw [map_mul, map_mul, map_mul, ha, hb]


theorem changeAction_isExpMap (u : k →+* K) {φ : A k →ₐ[k] Polynomial (A k)}
    (h : IsExpMap φ) : IsExpMap (changeAction u φ) := by
  intro R _ _ f
  let _ := ((algebraMap K R).comp u).toAlgebra
  let j : (A K →ₐ[K] R) → (A k →ₐ[k] R) := fun g =>
    AlgHom.mk (g.toRingHom.comp (changeField u)) (by
      intro c
      change g (changeField u (algebraMap k (A k) c)) = algebraMap K R (u c)
      rw [changeField_scalar, AlgHom.commutes])
  have inj : Function.Injective j := by
    intro g l he
    have hg (a : A k) : g (changeField u a) = l (changeField u a) := DFunLike.congr_fun he a
    apply extA K
    · simpa using hg (x k)
    · simpa using hg (y k)
    · simpa using hg (z k)
    · simpa using hg (t k)
  have e (g : A K →ₐ[K] R) (s : R) :
      j (expPoint (changeAction u φ) g s) = expPoint φ (j g) s := by
    apply AlgHom.ext
    intro a
    change Polynomial.eval₂ g.toRingHom s (changeAction u φ (changeField u a)) =
      Polynomial.eval₂ (g.toRingHom.comp (changeField u)) s (φ a)
    rw [changeAction_apply, Polynomial.eval₂_map]
  constructor
  · apply inj
    rw [e, expPoint_zero h]
  · intro s t
    apply inj
    rw [e, e, e, expPoint_add h]

end ZariskiCancellationCharZeroDimThree.Asanuma
