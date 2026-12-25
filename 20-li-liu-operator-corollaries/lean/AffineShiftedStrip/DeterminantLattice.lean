import AffineShiftedStrip.PolynomialCRT

/-! Primitive determinant lattices. Column pairs encode two by two matrices.
The argument also works for non-squarefree H, including H=1. -/
namespace AffineShiftedStrip.JointBlock
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

section Columns
variable {R : Type*} [CommRing R] {P Q A B z : R × R} {H : R}

def det (P Q : R × R) := P.1 * Q.2 - P.2 * Q.1

def cols (P Q z : R × R) : R × R :=
  (P.1*z.1 + Q.1*z.2, P.2*z.1 + Q.2*z.2)

theorem det_mul (P Q z w : R × R) :
    det (cols P Q z) (cols P Q w) = det P Q * det z w := by
  simp only [cols,det]
  ring

theorem companion (hp : IsCoprime P.1 P.2) : ∃ w, det P w = 1 := by
  obtain ⟨u,v,h⟩ := hp
  exact ⟨(-v,u), by simp only [det]; linear_combination h⟩

theorem primitive_coords (hp : IsCoprime (cols P Q z).1 (cols P Q z).2) :
    IsCoprime z.1 z.2 := by
  obtain ⟨u,v,h⟩ := hp
  refine ⟨u*P.1+v*P.2,u*Q.1+v*Q.2,?_⟩
  simp only [cols] at h
  linear_combination h

theorem det_zero (hp : IsCoprime P.1 P.2) (h : det P A = 0) :
    ∃ t : R, A.1 = P.1*t ∧ A.2 = P.2*t := by
  obtain ⟨u,v,hu⟩ := hp
  unfold det at h
  refine ⟨u*A.1+v*A.2,?_,?_⟩
  · linear_combination -A.1*hu - v*h
  · linear_combination -A.2*hu + u*h

theorem companion_unique (hp : IsCoprime P.1 P.2)
    (ha : det P A = H) (hb : det P B = H) :
    ∃ t : R, A.1 - B.1 = P.1*t ∧ A.2 - B.2 = P.2*t := by
  apply det_zero (A := (A.1-B.1,A.2-B.2)) hp
  simp only [det] at ha hb ⊢
  linear_combination ha - hb

theorem full_lattice (hp : IsCoprime P.1 P.2) (hq : det P Q = H) (A : R × R) :
    H ∣ det P A ↔ ∃ z, cols P Q z = A := by
  constructor
  · rintro ⟨b,hb⟩
    have hz : det P (A.1-Q.1*b,A.2-Q.2*b) = 0 := by
      simp only [det] at hq hb ⊢
      linear_combination hb - b*hq
    obtain ⟨a,h₁,h₂⟩ := det_zero hp hz
    exact ⟨(a,b), Prod.ext (sub_eq_iff_eq_add.mp h₁).symm (sub_eq_iff_eq_add.mp h₂).symm⟩
  rintro ⟨z,rfl⟩
  exact ⟨z.2, by simp only [det,cols] at hq ⊢; linear_combination z.2*hq⟩

theorem block_transfer (hp : IsCoprime P.1 P.2) (ha : H ∣ det P A)
    (hb : H ∣ det P B) : H ∣ det A B := by
  obtain ⟨w,hw⟩ := companion hp
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  refine ⟨a*det w B - b*det w A, ?_⟩
  unfold det at *
  linear_combination
    -(A.1*B.2-A.2*B.1)*hw + (w.1*B.2-w.2*B.1)*ha - (w.1*A.2-w.2*A.1)*hb

theorem block_eq (hp : IsCoprime P.1 P.2) (ha : IsCoprime A.1 A.2)
    (h : H ∣ det P A) (B : R × R) :
    H ∣ det P B ↔ H ∣ det A B := by
  have h' : H ∣ det A P := (show det A P = -det P A by unfold det; ring).symm ▸ dvd_neg.mpr h
  exact ⟨block_transfer hp h,block_transfer ha h'⟩

variable [IsDomain R]

theorem coords_injective (hq : det P Q = H) (hn : H ≠ 0) :
    Function.Injective (cols P Q) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have h' : det P Q ≠ 0 := hq ▸ hn
  apply Prod.ext <;> apply mul_left_cancel₀ h'
  · simp only [cols,det] at h₁ h₂ ⊢
    linear_combination Q.2*h₁ - Q.1*h₂
  · simp only [cols,det] at h₁ h₂ ⊢
    linear_combination P.1*h₂ - P.2*h₁

/-- Two primitive roots of the joint block induce bases related by an
actual special linear matrix. The equation is columnwise on every z. -/
theorem basis_change (hp : IsCoprime P.1 P.2) (ha : IsCoprime A.1 A.2)
    (hq : det P Q = H) (hb : det A B = H) (hn : H ≠ 0) (h : H ∣ det P A) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 2) R, ∀ z : R × R,
      cols A B z = cols P Q (M.val 0 0*z.1+M.val 0 1*z.2, M.val 1 0*z.1+M.val 1 1*z.2) := by
  obtain ⟨x,hx⟩ := (full_lattice hp hq A).mp h
  obtain ⟨y,hy⟩ := (full_lattice hp hq B).mp
    ((block_eq hp ha h B).mpr (by rw [hb]))
  have hxy := det_mul P Q x y
  rw [hx,hy,hb,hq] at hxy
  have hd : det x y = 1 := mul_left_cancel₀ hn (hxy.symm.trans (mul_one _).symm)
  refine ⟨⟨!![x.1,y.1; x.2,y.2], ?_⟩, ?_⟩
  · simpa [Matrix.det_fin_two,det,mul_comm] using hd
  intro z
  change cols A B z = cols P Q (x.1*z.1+y.1*z.2, x.2*z.1+y.2*z.2)
  rw [← hx,← hy]
  apply Prod.ext <;> simp only [cols] <;> ring

end Columns

variable {K : Type*} [Field K] {P Q : K[X] × K[X]} {H : K[X]}

/-- Choose c as the degree-reduced residue of -H/v modulo u. -/
theorem reduced_basis (hp : IsCoprime P.1 P.2) (hu : P.1.Monic) (H : K[X]) :
    ∃ Q : K[X] × K[X], det P Q = H ∧ Q.1.degree < P.1.degree ∧
      P.1 ∣ H + P.2 * Q.1 ∧ ∀ D : K[X] × K[X],
        det P D = H → D.1.degree < P.1.degree → D = Q := by
  obtain ⟨w,hw⟩ := companion hp
  let c := w.1*H %ₘ P.1
  let e := w.2*H - P.2 * (w.1*H /ₘ P.1)
  have hc : c.degree < P.1.degree := degree_modByMonic_lt _ hu
  have hdet : det P (c,e) = H := by
    simp only [det,c,e,modByMonic_eq_sub_mul_div] at hw ⊢
    linear_combination H*hw
  refine ⟨(c,e), hdet, hc, ⟨e,?_⟩, ?_⟩
  · simp only [det] at hdet ⊢
    linear_combination -hdet
  intro D hD hdeg
  obtain ⟨t,ht,_⟩ := companion_unique hp hD hdet
  have heq : D.1 = c := by
    rw [← (modByMonic_eq_self_iff hu).mpr hdeg, ← (modByMonic_eq_self_iff hu).mpr hc]
    exact modByMonic_eq_of_dvd_sub hu ⟨t,ht⟩
  apply Prod.ext heq
  apply mul_left_cancel₀ hu.ne_zero
  simp only [det,heq] at hD hdet ⊢
  linear_combination hD - hdet

def residue (H : K[X]) (P : K[X] × K[X]) : K[X] × K[X] →+ AdjoinRoot H where
  toFun A := AdjoinRoot.mk H (det P A)
  map_zero' := by simp [det]
  map_add' A B := by
    rw [← map_add]
    apply congrArg
    simp only [det,Prod.fst_add,Prod.snd_add]
    ring

theorem lattice_ker (P A : K[X] × K[X]) (H : K[X]) :
    A ∈ (residue H P).ker ↔ H ∣ det P A := AdjoinRoot.mk_eq_zero

theorem lattice_index [Fintype K] (hp : IsCoprime P.1 P.2) (hh : H.Monic) :
    (residue H P).ker.index = Fintype.card K ^ H.natDegree := by
  have hs : Function.Surjective (residue H P) := by
    intro x
    obtain ⟨T,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨w,hw⟩ := companion hp
    let Q := (w.1*T,w.2*T)
    have hQ : det P Q = T := by simp only [det,Q] at hw ⊢; linear_combination T*hw
    exact ⟨Q,by change AdjoinRoot.mk H (det P Q) = _; rw [hQ]⟩
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top]
  let : Fintype (Singular.Monics K H.natDegree) := Fintype.ofEquiv _ (Singular.monicEquiv _ _).symm
  let : Fintype (AdjoinRoot H) := Fintype.ofEquiv _ (Places.residues hh)
  rw [Nat.card_eq_fintype_card, Places.quotient_size H hh]

end
end AffineShiftedStrip.JointBlock
