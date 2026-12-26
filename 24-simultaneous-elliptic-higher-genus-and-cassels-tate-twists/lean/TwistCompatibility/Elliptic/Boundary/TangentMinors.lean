import TwistCompatibility.Transfer.Principal

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.Tangent
open Matrix
open TwistCompatibility.Upstream.Frequency
variable {R K : Type} [CommRing R] [Field K] {n v r : ℕ}

/-- Place a local vector in the indicated coordinates, adding repeated
coordinates. This convention also works for identically zero minors. -/
def embed (e : Fin r → Fin v) : (Fin r → R) →ₗ[R] (Fin v → R) where
  toFun u := ∑ i, u i • Pi.single (e i) 1
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem embed_cons (e : Fin r → Fin v) (j : Fin v) (u : Fin (r+1) → R) :
    embed (Fin.cons j e) u = u 0 • Pi.single j 1 + embed e (u ∘ Fin.succ) := by
  simp [embed,Fin.sum_univ_succ]

theorem embed_mul (A : Matrix (Fin n) (Fin v) R) (e : Fin r → Fin v)
    (u : Fin r → R) (i : Fin n) :
    (A *ᵥ embed e u) i = ∑ j, A i (e j) * u j := by
  simp [embed,mulVec_sum,mulVec_smul,Finset.sum_apply,mul_comm]

theorem restrict_mul (A : Matrix (Fin v) (Fin v) R) (e : Fin r → Fin v)
    (u : Fin r → R) (i : Fin r) :
    (A *ᵥ embed e u) (e i) = (A.submatrix e e *ᵥ u) i := embed_mul A e u _

theorem embed_form (A : Matrix (Fin v) (Fin v) R) (e : Fin r → Fin v)
    (u : Fin r → R) :
    embed e u ⬝ᵥ A *ᵥ embed e u = u ⬝ᵥ A.submatrix e e *ᵥ u := by
  conv_lhs => lhs; change ∑ i, u i • Pi.single (e i) 1
  rw [sum_dotProduct]
  simp only [smul_dotProduct,single_dotProduct,one_mul,restrict_mul,smul_eq_mul]
  rfl

variable (A : Matrix (Fin v) (Fin v) R) (e : Fin r → Fin v) (j : Fin v)

def augmented := A.submatrix (Fin.cons j e) (Fin.cons j e)

def cofactor := (augmented A e j).adjugate.col 0

def companion := embed (Fin.cons j e) (cofactor A e j)

theorem cofactor_head : cofactor A e j 0 = (A.submatrix e e).det := by
  rw [cofactor,col_apply,adjugate_fin_succ_eq_det_submatrix]
  simp [augmented,submatrix_submatrix,Function.comp_def]

theorem cofactor_eq :
    augmented A e j *ᵥ cofactor A e j = (augmented A e j).det • Pi.single 0 1 := by
  rw [cofactor,← mulVec_single_one,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]

/-- No division by a polynomial is needed on a principal chart. -/
theorem cofactor_identity :
    companion A e j ⬝ᵥ A *ᵥ companion A e j =
      (augmented A e j).det * (A.submatrix e e).det := by
  rw [companion,embed_form]
  change cofactor A e j ⬝ᵥ augmented A e j *ᵥ cofactor A e j = _
  rw [cofactor_eq,dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul,cofactor_head]

theorem companion_split : companion A e j =
    (A.submatrix e e).det • Pi.single j 1 + embed e (cofactor A e j ∘ Fin.succ) := by
  rw [companion,embed_cons,cofactor_head]

theorem map_companion {S : Type} [CommRing S] (f : R →+* S) :
    f ∘ companion A e j = companion (A.map f) e j := by
  have hh : f ∘ cofactor A e j = cofactor (A.map f) e j := by
    ext i
    exact congrArg (fun T => T i 0) (f.map_adjugate (augmented A e j))
  ext i
  simp only [companion,← hh,embed,Function.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Pi.single_apply,apply_ite f,
    map_zero,map_one]

variable (T : Matrix (Fin v) (Fin v) K)

theorem minors_vanish (hr : T.rank = r) : (augmented T e j).det = 0 := by
  by_contra hn
  have h := Transfer.minor_le T (Fin.cons j e : Fin (r+1) → Fin v) hn
  rw [hr,Fintype.card_fin] at h
  omega

theorem companion_kernel (hr : T.rank = r) (hd : (T.submatrix e e).det ≠ 0) :
    T *ᵥ companion T e j = 0 := by
  apply Pencil.principalKernel T e hd (by rwa [Fintype.card_fin])
  intro i
  have he := restrict_mul T (Fin.cons j e) (cofactor T e j) i.succ
  rw [Fin.cons_succ] at he
  change _ = (augmented T e j *ᵥ cofactor T e j) i.succ at he
  rw [companion,he,cofactor_eq,minors_vanish e j T hr,zero_smul]
  rfl

theorem embed_kernel (hd : (T.submatrix e e).det ≠ 0)
    {w : Fin r → K} (h : T *ᵥ embed e w = 0) : w = 0 := by
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [mulVec_zero]
  ext i
  rw [← restrict_mul,h]
  rfl

/-- The adjugate columns from these principal extensions span the kernel.
The formula applies also when the pivot or the kernel has dimension zero. -/
theorem kernel_expansion (hr : T.rank = r) (hd : (T.submatrix e e).det ≠ 0)
    (u : Fin v → K) (hu : T *ᵥ u = 0) :
    ∑ j, u j • companion T e j = (T.submatrix e e).det • u := by
  let w := ∑ j, u j • (cofactor T e j ∘ Fin.succ)
  have h : ∑ j, u j • companion T e j = (T.submatrix e e).det • u + embed e w := by
    simp_rw [companion_split,smul_add,Finset.sum_add_distrib,smul_comm (u _) (T.submatrix e e).det]
    rw [← Finset.smul_sum]
    have h' : ∑ j, u j • Pi.single j (1 : K) = u := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [h']
    simp [w]
  have hz : T *ᵥ embed e w = 0 := by
    have eq := congrArg T.mulVec h
    rw [mulVec_sum,mulVec_add,mulVec_smul,hu,smul_zero,zero_add] at eq
    simp_rw [mulVec_smul,companion_kernel e _ T hr hd,smul_zero,Finset.sum_const_zero] at eq
    exact eq.symm
  rw [h,embed_kernel e T hd hz,map_zero,add_zero]

theorem principal_chart (ht : Tᵀ = T) :
    ∃ e : Fin T.rank → Fin v, (T.submatrix e e).det ≠ 0 := by
  obtain ⟨P,hp,hd⟩ := Transfer.principal T ht
  let g := (Fintype.equivFinOfCardEq (show Fintype.card ↥P = T.rank by simpa using hp)).symm
  exact ⟨Subtype.val ∘ g, by rwa [← det_submatrix_equiv_self g] at hd⟩

end TwistCompatibility.Elliptic.Boundary.Tangent
