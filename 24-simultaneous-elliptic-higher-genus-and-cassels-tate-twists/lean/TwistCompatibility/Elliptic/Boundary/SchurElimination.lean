import TwistCompatibility.Elliptic.TwoOutput
import TwistCompatibility.Elliptic.Boundary.TangentFrequency

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.Elimination
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Upstream.Graph.Data
open TwistCompatibility.Elliptic.Ports
open Matrix hiding row row_sub row_diagonal
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {k m r n : ℕ}

section Maximal
variable [DecidableEq K] (D : Data K k)

abbrev Bottom := {i // D.e i = 0}

def lowerMatrix : Matrix (Bottom D) (Bottom D) K := D.W.submatrix (Subtype.val : Bottom D → Fin k) Subtype.val

theorem choose_pivot :
    ∃ (r : ℕ) (u : Split k (lowerMatrix D).rank r),
      (∀ i, D.e (left u i) = 0) ∧ IsUnit (D.pivot u).det := by
  have sym : (lowerMatrix D)ᵀ = lowerMatrix D := by
    ext i j; exact D.zero_symmetric j.property _
  obtain ⟨P,hp,hd⟩ := Transfer.principal _ sym
  let g := (Fintype.equivFinOfCardEq (show Fintype.card ↥P = (lowerMatrix D).rank by
    simpa using hp)).symm
  let f := fun i => (g i).val.val
  have hi : Function.Injective f :=
    Subtype.val_injective.comp (Subtype.val_injective.comp g.injective)
  let T := {x // x ∉ Set.range f}
  let u : Split k (lowerMatrix D).rank (Fintype.card T) :=
    ((Equiv.ofInjective f hi).sumCongr (Fintype.equivFin T).symm).trans
      (Equiv.sumCompl (fun x => x ∈ Set.range f))
  refine ⟨_,u,fun i => (g i).val.property,isUnit_iff_ne_zero.mpr ?_⟩
  rw [← det_submatrix_equiv_self g] at hd
  exact hd

theorem maximal_normal (u : Split k (lowerMatrix D).rank r) (hs : ∀ i, D.s i = 0)
    (he : ∀ i, D.e (left u i) = 0) (hd : IsUnit (D.pivot u).det) :
    Normal (D.reduced u he) := by
  let T := {i | D.e (right u i) = 0}
  let := Matrix.invertibleOfIsUnitDet (D.pivot u) hd
  have hmax (l : ℕ) (hl : l = 1 ∨ l = 2) (f : Fin l → Fin r) (hf : ∀ i, f i ∈ T) :
      (bordered (D.pivot u) (D.cross u) (D.remain u) f).det = 0 := by
    let b : Fin (lowerMatrix D).rank ⊕ Fin l → Bottom D :=
      Sum.elim (fun i => ⟨left u i,he i⟩) (fun j => ⟨right u (f j),hf j⟩)
    have eq : bordered (D.pivot u) (D.cross u) (D.remain u) f =
        (lowerMatrix D).submatrix b b := by
      ext (i|i) (j|j)
      · rfl
      · rfl
      · exact D.zero_symmetric (he j) _
      · rfl
    rw [eq]
    by_contra hn
    have h := Transfer.minor_le _ b hn
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have hz := schurZero _ _ _ T (D.pivot_symm u he)
    (fun _ hi _ _ => D.zero_symmetric hi _) hmax
  exact ⟨fun i => hs _,fun i j hi hj => hz i hi j hj⟩

/-- The reordering in the scalar block is a single permutation of both axes. -/
def BlockForm : Prop :=
  ∃ (n m : ℕ) (u : Split k n m) (G : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin n) K),
    (∀ i, D.e (left u i) = 1) ∧ (∀ i, D.e (right u i) = 0) ∧
    D.W.submatrix u u = fromBlocks G Bᵀ B 0

theorem block_form (h : Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1) : BlockForm D := by
  let A := {i // D.e i ≠ 0}
  let B := {i // ¬D.e i ≠ 0}
  let u : Split k (Fintype.card A) (Fintype.card B) :=
    ((Fintype.equivFin A).symm.sumCongr (Fintype.equivFin B).symm).trans
      (Equiv.sumCompl (fun i => D.e i ≠ 0))
  have hz (i) : D.e (right u i) = 0 := not_not.mp ((Fintype.equivFin B).symm i).property
  refine ⟨_,_,u,D.pivot u,D.W.submatrix (right u) (left u),
    fun i => (he _).resolve_left ((Fintype.equivFin A).symm i).property,hz,?_⟩
  ext (i|i) (j|j)
  · rfl
  · exact (D.zero_symmetric (hz j) _).symm
  · rfl
  · exact h.2 _ _ (hz i) (hz j)

end Maximal

section Schur
variable (P : Ports K n) (D : Data K k) (f : Fin k → K) (u : Split k m r)
    (he : ∀ i, D.e (left u i) = 0) (hd : IsUnit (D.pivot u).det)

omit [CharP K 2] in
theorem adjusted_shift (δ a b : K) :
    (P.shift δ).adjusted a b = P.adjusted a (δ+b) := by
  simp only [adjusted,shift,add_smul]
  congr 1
  abel

include he hd in
theorem both_outputs (p : Fin n → K) (v : Fin k → V K)
    (hv : ∀ i, row (D.W (left u i)) v = f (left u i) • P.c p) :
    P.output D f p v ↔
      (P.shift ((f ∘ left u) ⬝ᵥ (D.pivot u)⁻¹ *ᵥ (f ∘ left u))).output
        (D.reduced u he) (residual D f u) p (v ∘ right u) := by
  refine ⟨P.schur_output D f u he hd p v hv,?_⟩
  rintro ⟨hE,hF⟩
  change row (residual D f u) (v ∘ right u) = P.F p + correction D f u • P.c p at hF
  refine ⟨?_,?_⟩
  · rw [split_row u D.e,show row (D.e ∘ left u) (v ∘ left u) = 0 by simp [row,he],zero_add]
    exact hE
  · rw [output_correction D f u he hd _ _ hv,hF]
    ext i
    simp only [Pi.add_apply,CharTwo.add_cancel_right]

include hd in
theorem pivot_solution (p : Fin n → K) (w : Fin r → V K) :
    ∃ v, v ∘ right u = w ∧ ∀ i, row (D.W (left u i)) v = f (left u i) • P.c p := by
  let a := fun i => row (D.cross u i) w + f (left u i) • P.c p
  let v (i) := Sum.elim (fun j => row ((D.pivot u)⁻¹ j) a) w (u.symm i)
  have hr : v ∘ right u = w := by ext; simp [v,right]
  have hl : v ∘ left u = fun j => row ((D.pivot u)⁻¹ j) a := by ext; simp [v,left]
  refine ⟨v,hr,?_⟩
  intro i
  rw [D.split_left u,hl,hr,← row_mul,mul_nonsing_inv _ hd,row_one]
  change row (D.cross u i) w + f (left u i) • P.c p + row (D.cross u i) w = _
  ext j
  simp only [Pi.add_apply]
  grind

include he hd in
/-- Equivalence of the full solution conditions on each prescribed residual
vector. The pivot sites are fixed to parameter zero. -/
theorem schur_exact (hs : ∀ i, D.s i = 0)
    (p : Fin n → K) (z : Fin r → K) (w : Fin r → V K) :
    (∃ v, v ∘ right u = w ∧ P.output D f p v ∧
      ∀ i, P.site D f p v i (extendZero u z i)) ↔
    let Q := P.shift (correction D f u)
    let A := D.reduced u he
    let g := residual D f u
    Q.output A g p w ∧ ∀ i, Q.site A g p w i (z i) := by
  have right_site (v : Fin k → V K)
      (hv : ∀ i, row (D.W (left u i)) v = f (left u i) • P.c p) (i : Fin r) :
      P.site D f p v (right u i) (extendZero u z (right u i)) ↔
      (P.shift (correction D f u)).site (D.reduced u he) (residual D f u) p (v ∘ right u) i (z i) := by
    rw [site,site,input_correction P D f u he hd p v hv,
      show extendZero u z (right u i) = z i by simp [extendZero,right]]
    rfl
  constructor
  · rintro ⟨v,rfl,ho,h⟩
    have hv (i) : row (D.W (left u i)) v = f (left u i) • P.c p := by
      apply P.remove_zero D f _ p v (he i) (hs _)
      simpa only [extendZero,left,Equiv.symm_apply_apply,Sum.elim_inl] using h (left u i)
    exact ⟨(both_outputs P D f u he hd p v hv).mp ho,fun i => (right_site v hv i).mp (h _)⟩
  · rintro ⟨ho,h⟩
    obtain ⟨v,rfl,hv⟩ := pivot_solution P D f u hd p w
    refine ⟨v,rfl,(both_outputs P D f u he hd p v hv).mpr ho,fun i => ?_⟩
    obtain ⟨j|j,rfl⟩ := u.surjective i
    · change P.site D f p v (left u j) (extendZero u z (left u j))
      have e : P.input D f p v (left u j) = 0 := by
        rw [input,hv,he,zero_smul,add_zero]
        ext; exact CharTwo.add_self_eq_zero _
      rw [site,e,map_zero,he,hs,show extendZero u z (left u j) = 0 by simp [extendZero,left]]
      ext i
      fin_cases i <;> simp [A,mulVec,dotProduct,Fin.sum_univ_two]
    · exact (right_site v hv j).mpr (h j)

theorem quadratic_identity (p : Fin n → K) (v : Fin k → V K) (i : Fin k) (z : K)
    (hi : D.e i = 0 ∨ D.e i = 1) (h : P.site D f p v i z) :
    let a := D.C i (v i)
    let b := D.C i (P.input D f p v i)
    pair a b + D.e i * a 0 * a 1 +
      (b 0 + b 1 + D.s i * (a 0 + a 1) + D.e i * a 1)^2 = 0 ∧
    (D.e i = 0 → D.s i = 0 → quadric (D.s i) (D.e i) a b = pair a b + (b 0 + b 1)^2) := by
  intro a b
  constructor
  · change quadric _ _ a b = _
    rw [show b = A (D.s i) (D.e i) z *ᵥ a from h]
    exact graphQuadric _ _ _ _ (by rcases hi with h|h <;> simp [h])
  · intro h₁ h₂
    simp [quadric,h₁,h₂]

theorem lower_invertible (z : K) :
    (A 0 0 z).det = z^2 ∧ (IsUnit (A 0 0 z).det ↔ z ≠ 0) := by
  have h : A (0 : K) 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have e := graphDet 0 0 z 0
  rw [h,sub_zero,add_zero] at e
  rw [e,isUnit_iff_ne_zero]
  exact ⟨rfl,not_congr sq_eq_zero_iff⟩

end Schur

/-- A single maximal pivot, including the empty one, yields the displayed
block form, preserves every adjusted regularity test and solves the
two-output avoidance problem on the remaining sites. -/
theorem maximal_elimination (P : Ports (ZMod 2) 2) (D : Data (ZMod 2) k) (f : Fin k → ZMod 2)
    (hi : P.Isotropic) (ht : ∀ a b, (P.adjusted a b).regular) :
    let W := D.normalizedData
    ∃ (r : ℕ) (u : Split k (lowerMatrix W).rank r) (he : ∀ i, W.e (left u i) = 0),
      IsUnit (W.pivot u).det ∧
      let Q := P.shift (correction W f u)
      let A := W.reduced u he
      Normal A ∧ BlockForm A ∧ (∀ a b, (Q.adjusted a b).regular) ∧
        Q.Avoid A (residual W f u) := by
  intro W
  obtain ⟨r,u,he,hd⟩ := choose_pivot W
  have h := maximal_normal W u (fun _ => rfl) he hd
  have hb : ∀ i, (W.reduced u he).e i = 0 ∨ (W.reduced u he).e i = 1 := by
    intro i
    exact (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) _
  have ok (a b) : ((P.shift (correction W f u)).adjusted a b).regular := by
    rw [adjusted_shift]
    apply ht
  refine ⟨r,u,he,hd,h,block_form _ h hb,ok,?_⟩
  exact Ports.reduced _ _ _ h ⟨P.shift_isotropic hi _,Or.inl
    (by simpa [adjusted] using ok 0 0)⟩

end TwistCompatibility.Elliptic.Boundary.Elimination
