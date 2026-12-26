import AlgebraicLifting.Macaulay.Universal

/-! A deformation through a normalized common point avoids exceptional denominators. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]

theorem determinant_kills {f : Fin n → Form n R} (hf : ∀ i, (f i).IsHomogeneous (d i))
    {x : Fin n → R} (hz : ∀ i, eval x (f i) = 0) (j : Fin n) :
    (macaulayMatrix d f).det * x j ^ critical d = 0 := by
  let M := macaulayMatrix d f
  let v := fun s : Rows d => eval x (monomial s.val (1 : R))
  have hv : v ᵥ* M = 0 := by
    funext t
    let i := first 1 t
    let p := f i * monomial (t.val - Finsupp.single i (d i)) 1
    have he : expandLayer (fun s : Rows d => p.coeff s.val) = p := by
      rw [expandLayer_clip,clip_hom (entry_hom hf (first_mem 1 t)),ite_eq_left (add_zero _)]
    have hh : (v ᵥ* M) t = eval x (expandLayer (fun s : Rows d => p.coeff s.val)) := by
      rw [vecMul,dotProduct,expandLayer,map_sum]
      apply sum_congr rfl
      intro s _
      rw [show monomial s.val (p.coeff s.val) = C (p.coeff s.val) * monomial s.val (1 : R)
          by rw [C_mul_monomial,mul_one], map_mul,eval_C,mul_comm]
      rfl
    rw [hh,he,map_mul,hz,zero_mul]
    rfl
  have ha := congrArg (fun w => w ᵥ* M.adjugate) hv
  rw [Matrix.vecMul_vecMul, mul_adjugate, vecMul_smul,vecMul_one,zero_vecMul] at ha
  let s : Rows d := ⟨Finsupp.single j (critical d),mem_layers.mpr (by simp)⟩
  have hs : v s = x j ^ critical d := by
    simp [v,s,← X_pow_eq_monomial]
  simpa only [Pi.smul_apply,smul_eq_mul,hs,Pi.zero_apply] using congrFun ha s

variable [NeZero n]
def topIndex (n : ℕ) [NeZero n] : Fin n := ⟨n - 1,by have := NeZero.ne n; omega⟩
def axis (R : Type*) [CommRing R] (j : Fin n) : R := if j = (topIndex n) then 1 else 0

def endpoint (d : Fin n → ℕ) (i : Fin n) : Form n R :=
  if i = (topIndex n) then 0 else powers d i

theorem endpoint_zero (hd : ∀ i, 0 < d i) (i : Fin n) :
    eval (axis (n := n) R) (endpoint d i) = 0 := by
  by_cases h : i = (topIndex n)
  · simp [endpoint,h]
  simp [endpoint,powers,h,axis,zero_pow (hd i).ne']

theorem correction_endpoint (d : Fin n → ℕ) :
    (macaulayMinor d (endpoint d : Fin n → Form n R)).det = 1 := by
  have he : ∀ i, i ≠ ((topIndex n) : Fin n) → (endpoint d i : Form n R) = powers d i :=
    fun i hi => by simp [endpoint,hi]
  have hx (s : {s : Rows d // nonreduced s}) : first 1 s.val ≠ topIndex n := by
    intro h
    have hl : first 1 s.val ≤ lastHit 1 s.val := first_le 1 (last_mem 1 s.val)
    exact (first_ne_last 1 s.val).mpr s.property (le_antisymm hl
      (h.symm ▸ (show lastHit 1 s.val ≤ topIndex n from Fin.le_def.mpr (by simp [topIndex]; omega))))
  have hm : macaulayMinor d (endpoint d : Fin n → Form n R) = minorFor d 1 (powers d) := by
    ext s t
    simp only [macaulayMinor,minorFor,submatrix_apply,matrixFor,
      of_apply,entry,he _ (hx t)]
  rw [hm,minor_powers,det_one]

omit [NeZero n] in
theorem deform_cancel (a b c : Polynomial R) (k : ℕ)
    (hz : b * a * c ^ k = 0)
    (hb : Polynomial.evalRingHom 0 b = 1) (hc : Polynomial.evalRingHom 0 c = 1) :
    Polynomial.evalRingHom 1 a = 0 := by
  let w := b * c ^ k
  have hw : Polynomial.evalRingHom 0 w = 1 := by
    rw [show w = _ from rfl,map_mul,hb,map_pow,hc,one_pow,one_mul]
  have hw' : w.coeff 0 = 1 := (Polynomial.coeff_zero_eq_eval_zero _).trans hw
  have hn := Polynomial.mem_nonZeroDivisors_of_coeff_mem (p := w) 0
    (by rw [hw']; exact one_mem _)
  rw [mul_comm b,mul_assoc] at hz
  exact (congrArg (Polynomial.evalRingHom 1) (hn.2 a hz)).trans (map_zero _)

set_option maxHeartbeats 320000 in
theorem deform_zero (hd : ∀ i, 0 < d i) {f : Fin n → Form n R} (y : Fin n → Polynomial R)
    (h : Fin n → Form n (Polynomial R)) (hh : ∀ i, (h i).IsHomogeneous (d i))
    (hz : ∀ i, eval y (h i) = 0)
    (hy : Polynomial.eval 0 (y (topIndex n)) = 1)
    (h₀ : (fun i => MvPolynomial.map (Polynomial.evalRingHom 0) (h i)) = endpoint d)
    (h₁ : (fun i => MvPolynomial.map (Polynomial.evalRingHom 1) (h i)) = f) :
    macaulayResN d hd f = 0 := by
  have hk := determinant_kills hh hz (topIndex n)
  rw [specialization_formula hd hh] at hk
  have hb : Polynomial.evalRingHom 0 (macaulayMinor d h).det = 1 := by
    rw [macaulayMinor,map_minor,h₀]
    exact correction_endpoint d
  have he := deform_cancel (macaulayResN d hd h) (macaulayMinor d h).det (y (topIndex n))
    (critical d) hk hb hy
  have eq := map_macaulayRes (Polynomial.evalRingHom 1) hd h
  rw [h₁] at eq
  exact eq.symm.trans he

theorem chart_zero (hd : ∀ i, 0 < d i) {f : Fin n → Form n R} (hf : ∀ i, (f i).IsHomogeneous (d i))
    {x : Fin n → R} (hz : ∀ i, eval x (f i) = 0) {k : Fin n} (hk : x k = 1) :
    macaulayResN d hd f = 0 := by
  let t := (Polynomial.X : Polynomial R)
  let c := Polynomial.C (1 - x (topIndex n))
  let L : Form n (Polynomial R) := X (topIndex n) + C c * X k
  let y := fun i => t * Polynomial.C (x i) + (1-t) * Polynomial.C (axis (n := n) R i)
  let g := fun i => C t * MvPolynomial.map Polynomial.C (f i) +
      C (1-t) * MvPolynomial.map Polynomial.C (endpoint d i)
  let h := fun i => g i - C (eval y (g i)) * L ^ d i
  have hl : eval y L = 1 := by
    simp only [L,map_add,eval_X,map_mul,eval_C,y,hk,map_one,c,map_sub,axis]
    by_cases e : k = (topIndex n)
    · subst k
      simp [hk]
    simp [e]
    ring
  have hg (i : Fin n) : (g i).IsHomogeneous (d i) := by
    have he : (endpoint d i : Form n R).IsHomogeneous (d i) := by
      unfold endpoint
      split_ifs
      · exact isHomogeneous_zero _ _ _
      exact powers_hom d i
    exact ((hf i |>.map Polynomial.C).C_mul _).add ((he.map Polynomial.C).C_mul _)
  have hh (i : Fin n) : (h i).IsHomogeneous (d i) := by
    have hl' : L.IsHomogeneous 1 := (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    apply (hg i).sub
    simpa only [one_mul] using (hl'.pow (d i)).C_mul (eval y (g i))
  have hy₀ : (Polynomial.evalRingHom 0 : Polynomial R →+* R) ∘ y = axis (n := n) R := by
    funext i
    simp [Function.comp_apply,y,t,Polynomial.coe_evalRingHom]
  have hy₁ : (Polynomial.evalRingHom 1 : Polynomial R →+* R) ∘ y = x := by
    funext i
    simp [Function.comp_apply,y,t,Polynomial.coe_evalRingHom]
  have evalC (a : R) : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id R :=
    RingHom.ext fun _ => Polynomial.eval_C
  refine deform_zero hd y h hh (fun i => by simp [h,hl]) ?_ ?_ ?_
  · simp [y,t,axis]
  · funext i
    unfold h
    rw [map_sub,map_mul,map_C,map_eval,hy₀]
    have eg : MvPolynomial.map (Polynomial.evalRingHom 0) (g i) = endpoint d i := by
      simp [g,t,MvPolynomial.map_map,Polynomial.coe_evalRingHom,evalC,MvPolynomial.map_id]
    rw [eg,endpoint_zero hd,map_zero,zero_mul,sub_zero]
  · funext i
    unfold h
    rw [map_sub,map_mul,map_C,map_eval,hy₁]
    have eg : MvPolynomial.map (Polynomial.evalRingHom 1) (g i) = f i := by
      simp [g,t,MvPolynomial.map_map,Polynomial.coe_evalRingHom,evalC,MvPolynomial.map_id]
    rw [eg,hz,map_zero,zero_mul,sub_zero]


end AlgebraicLifting.Macaulay
