import AlgebraicLifting.GTheorem.Parameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical
variable {σ K T ι : Type} [Field K]

abbrev Coord (ι σ : Type) := MvPolynomial (Option ι × σ) (ZMod 2)
abbrev Func (ι σ : Type) := FractionRing (Coord ι σ)

def generic (i : Option ι) (j : σ) : Func ι σ :=
  algebraMap (Coord ι σ) _ (X (i,j))

def rows [Fintype σ] (i : Option ι) : Poly σ (Func ι σ) := form (generic i)

theorem full_rank [Fintype ι] {S : Finset σ} (e : ι ≃ S) :
    IsUnit (Matrix.of (fun i j : ι => generic (some i) (e j).val)).det := by
  let M : Matrix ι ι (Coord ι σ) := Matrix.of fun i j => X (some i,(e j).val)
  let f : Coord ι σ →+* ZMod 2 := eval fun z =>
    if h : z.2 ∈ S then if z.1 = some (e.symm ⟨z.2,h⟩) then 1 else 0 else 0
  have he : f.mapMatrix M = 1 := by
    ext i j
    change f (X (some i,(e j).val)) = _
    simp [f,eval_X,(e j).property,Matrix.one_apply]
  have hn : M.det ≠ 0 := by
    intro h
    have hh := f.map_det M
    rw [he,Matrix.det_one,h,map_zero] at hh
    exact zero_ne_one hh
  let g := algebraMap (Coord ι σ) (Func ι σ)
  change IsUnit (g.mapMatrix M).det
  rw [← g.map_det,isUnit_iff_ne_zero]
  exact (map_ne_zero_iff g (IsFractionRing.injective _ _)).mpr hn

theorem generic_parameters [Fintype ι] [Fintype σ] {F : T → Finset σ}
    (hF : ∀ t, (F t).card = Fintype.card ι) :
    Parameters F (fun i : ι => rows (some i)) := by
  let e (t : T) : ι ≃ F t := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hF])
  let a := fun i : ι => (generic (some i) : σ → Func ι σ)
  let M (t : T) := Matrix.of fun i j : ι => a i (e t j)
  exact ⟨fun t => solve_row (e t) a _ (Matrix.nonsing_inv_mul (M t) (full_rank (e t))),
    fun t => independent_row (e t) a _ (Matrix.mul_nonsing_inv (M t) (full_rank (e t)))⟩

theorem coeffD_C (D : Diff K) (a : K) :
    coeffD D (C a : Poly σ K) = C (D.toAddMonoidHom a) := coeffD_mono _ 0 _

theorem generic_diff [Fintype σ] : IndependentRows (rows (σ := σ) (ι := ι)) := by
  intro i j
  let δ : Diff (Coord ι σ) :=
    ⟨(pderiv (i,j)).toLinearMap.toAddMonoidHom,fun _ _ => pderiv_mul⟩
  obtain ⟨D,hD⟩ := δ.lift (Func ι σ)
  have hh (k : Option ι) (l : σ) :
      D.toAddMonoidHom (generic k l) = if (k,l) = (i,j) then 1 else 0 := by
    rw [generic,hD]
    change algebraMap (Coord ι σ) _ (pderiv (i,j) (X (k,l))) = _
    split
    next h => rw [h,pderiv_X_self,map_one]
    next h => rw [pderiv_X_of_ne h,map_zero]
  refine ⟨D,?_,fun k hk => ?_⟩
  · simp [rows,form,map_sum,coeffD_mul,coeffD_C,coeffD_X,hh,ite_mul]
  simp [rows,form,map_sum,coeffD_mul,coeffD_C,coeffD_X,hh,hk]

end AlgebraicLifting.GTheorem
