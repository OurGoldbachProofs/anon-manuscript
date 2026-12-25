import AlgebraicLifting.CharTwo.Local

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer
open Matrix
variable {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]

theorem endpoint (f : Bit →+* K) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (B : Matrix ι ι Bit) (hb : Bᵀ = B) (hr : B.rank ≤ 2) (t : K) :
    ∃ b : Bit, (A + liftB f B t).rank ≤ (A + f.mapMatrix (b • B)).rank := by
  let M := A + liftB f B t
  obtain ⟨P,hp,hd⟩ := principal M (by simp only [M, transpose_add, ha, liftSym f hb])
  let e := (Subtype.val : ↥P → ι)
  have h (v : K) := detAffine f (A.submatrix e e) (by rw [transpose_submatrix,ha])
    (B.submatrix e e) (by rw [transpose_submatrix,hb]) ((B.rank_submatrix_le e e).trans hr) v
  have hex : ∃ b : Bit, ((A + f.mapMatrix (b • B)).submatrix e e).det ≠ 0 := by
    by_contra! hh
    have h0 : (A.submatrix e e).det = 0 := by simpa using hh 0
    have h1 := hh 1
    rw [← liftBit, map_one] at h1
    change (A.submatrix e e + liftB f (B.submatrix e e) 1).det = 0 at h1
    apply hd
    change (A.submatrix e e + liftB f (B.submatrix e e) t).det = 0
    rw [h t, h0, h1, mul_zero, mul_zero, add_zero]
  obtain ⟨b,hb'⟩ := hex
  exact ⟨b, by simpa only [Fintype.card_coe,hp] using minor_le _ e hb'⟩

theorem descend (f : Bit →+* K) (A : Matrix ι ι Bit) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι Bit) (hb : ∀ i, (B i)ᵀ = B i) (hr : ∀ i, (B i).rank ≤ 2)
    (z : κ → K) (S : Finset κ) :
    ∃ b : κ → Bit, (f.mapMatrix A + ∑ i ∈ S, liftB f (B i) (z i)).rank ≤
      (A + ∑ i ∈ S, b i • B i).rank := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨0, by simpa only [Finset.sum_empty,add_zero] using (map_rank f A ha).le⟩
  | @insert i S hi ih =>
    let T := f.mapMatrix A + ∑ j ∈ S, liftB f (B j) (z j)
    have ht : Tᵀ = T := by
      rw [show T = _ + _ from rfl, transpose_add, transpose_sum,
        show (f.mapMatrix A)ᵀ = f.mapMatrix A from congrArg f.mapMatrix ha]
      simp_rw [fun j => liftSym f (hb j) (z j)]
    obtain ⟨u,hu⟩ := endpoint f T ht (B i) (hb i) (hr i) (z i)
    obtain ⟨b,hb'⟩ := ih (A + u • B i) (by rw [transpose_add, ha, transpose_smul, hb])
    refine ⟨Function.update b i u, ?_⟩
    have hs : ∑ j ∈ S, Function.update b i u j • B j = ∑ j ∈ S, b j • B j :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Function.update_self, hs,
      add_comm (liftB f (B i) (z i)), ← add_assoc, ← add_assoc]
    refine hu.trans ?_
    rw [map_add, add_right_comm] at hb'
    exact hb'

variable [Fintype κ]
open MvPolynomial
abbrev Poly (κ : Type) := MvPolynomial κ Bit
abbrev Rat (κ : Type) := FractionRing (Poly κ)

def pencil (A : Matrix ι ι Bit) (B : κ → Matrix ι ι Bit) (b : κ → Bit) :=
  A + ∑ i, b i • B i

def poly (A : Matrix ι ι Bit) (B : κ → Matrix ι ι Bit) : Matrix ι ι (Poly κ) :=
  C.mapMatrix A + ∑ i, liftB C (B i) (X i)

def generic (A : Matrix ι ι Bit) (B : κ → Matrix ι ι Bit) :=
  (algebraMap (Poly κ) (Rat κ)).mapMatrix (poly A B)

theorem mapPoly {L : Type} [Field L] (g : Poly κ →+* L)
    (A : Matrix ι ι Bit) (B : κ → Matrix ι ι Bit) :
    g.mapMatrix (poly A B) =
    (g.comp C).mapMatrix A + ∑ i, liftB (g.comp C) (B i) (g (X i)) := by
  rw [poly, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ext j k
  simp [liftB]

theorem evaluation (A : Matrix ι ι Bit) (B : κ → Matrix ι ι Bit) (b : κ → Bit) :
    (eval b).mapMatrix (poly A B) = pencil A B b := by
  rw [mapPoly]
  have h : (eval b).comp C = RingHom.id Bit := by ext; simp
  simp only [h, eval_X]
  unfold pencil
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact liftBit (RingHom.id Bit) (B i) (b i)

theorem specializes (A : Matrix ι ι Bit) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι Bit) (hb : ∀ i, (B i)ᵀ = B i) (b : κ → Bit) :
    (pencil A B b).rank ≤ (generic A B).rank := by
  have hs : (pencil A B b)ᵀ = pencil A B b := by simp [pencil, transpose_sum, ha, hb]
  obtain ⟨P,hp,hd⟩ := principal _ hs
  let e := (Subtype.val : ↥P → ι)
  let g := algebraMap (Poly κ) (Rat κ)
  have h : ((generic A B).submatrix e e).det ≠ 0 := by
    change (g.mapMatrix ((poly A B).submatrix e e)).det ≠ 0
    rw [← RingHom.map_det, map_ne_zero_iff g (IsFractionRing.injective _ _)]
    intro hz
    apply hd
    rw [← evaluation]
    change ((eval b).mapMatrix ((poly A B).submatrix e e)).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  simpa only [Fintype.card_coe,hp] using minor_le _ e h

theorem binaryMax (A : Matrix ι ι Bit) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι Bit) (hb : ∀ i, (B i)ᵀ = B i) (hr : ∀ i, (B i).rank ≤ 2) :
    IsGreatest (Set.range fun b => (pencil A B b).rank) (generic A B).rank := by
  let g := algebraMap (Poly κ) (Rat κ)
  obtain ⟨b,h⟩ := descend (g.comp C) A ha B hb hr (fun i => g (X i)) Finset.univ
  have hu := specializes A ha B hb
  refine ⟨⟨b, (hu b).antisymm ?_⟩, ?_⟩
  · rw [generic, mapPoly]
    exact h
  · rintro _ ⟨c,rfl⟩
    exact hu c

theorem binaryDet (A : Matrix ι ι Bit) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι Bit) (hb : ∀ i, (B i)ᵀ = B i) (hr : ∀ i, (B i).rank ≤ 2) :
    (∃ b, (pencil A B b).det ≠ 0) ↔ (generic A B).det ≠ 0 := by
  have iff' {F : Type} [Field F] (T : Matrix ι ι F) :
      T.det ≠ 0 ↔ Fintype.card ι ≤ T.rank := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
      mulVec_surjective_iff_rank_eq_card]
    exact ⟨fun h => h.ge, fun h => T.rank_le_card_width.antisymm h⟩
  obtain ⟨⟨b,he⟩,_⟩ := binaryMax A ha B hb hr
  rw [iff']
  constructor
  · rintro ⟨c,h⟩
    exact ((iff' _).mp h).trans (specializes A ha B hb c)
  · intro h
    exact ⟨b,(iff' _).mpr (h.trans he.ge)⟩

end AlgebraicLifting.CharTwo.Transfer
