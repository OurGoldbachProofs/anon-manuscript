import Char2Symplectic.EvenLift
import Char2Symplectic.Transfer.Principal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Even
open Matrix Transfer
variable {ι κ F K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]
  [Field F] [Fintype F] [CharP F 2]

def root (a : F) : F :=
  ((Finite.injective_iff_surjective.mp (frobenius_inj F 2)) a).choose

theorem root_sq (a : F) : root a ^ 2 = a :=
  ((Finite.injective_iff_surjective.mp (frobenius_inj F 2)) a).choose_spec

def liftB {R : Type} [CommRing R] (f : F →+* R) (B : Matrix ι ι F) (t : R) :=
  bend (Fintype.card F) (f.mapMatrix B) (fun i => f (root (B i i))) t

omit [CharP K 2] in
theorem liftSym (f : F →+* K) {B : Matrix ι ι F} (h : Bᵀ = B) (t : K) :
    (liftB f B t)ᵀ = liftB f B t := by
  rw [liftB,bend,transpose_add,transpose_smul,transpose_smul,
    show (f.mapMatrix B)ᵀ = f.mapMatrix B from congrArg f.mapMatrix h]
  congr 2
  ext i j; exact mul_comm _ _

theorem onField (f : F →+* K) (B : Matrix ι ι F) (a : F) :
    liftB f B (f a) = f.mapMatrix (a • B) := by
  rw [liftB,bend,← map_pow,FiniteField.pow_card,CharTwo.add_self_eq_zero,zero_smul,add_zero]
  ext; simp

theorem endpoint (f : F →+* K) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (B : Matrix ι ι F) (hb : Bᵀ = B) (hr : B.rank ≤ Fintype.card F) (t : K) :
    ∃ b : F, (A + liftB f B t).rank ≤ (A + f.mapMatrix (b • B)).rank := by
  let M := A + liftB f B t
  obtain ⟨P,hp,hd⟩ := principal M (by simp only [M, transpose_add, ha, liftSym f hb])
  let e := (Subtype.val : ↥P → ι)
  have hB : (f.mapMatrix B)ᵀ = f.mapMatrix B := congrArg f.mapMatrix hb
  obtain ⟨b,h⟩ := descendDet f (A.submatrix e e) ((f.mapMatrix B).submatrix e e)
    (fun i => f (root (B (e i) (e i)))) (by rw [transpose_submatrix,ha])
    (by rw [transpose_submatrix,hB]) (by intro i; rw [← map_pow,root_sq]; rfl)
    (((f.mapMatrix B).rank_submatrix_le e e).trans ((map_rank f B hb).le.trans hr)) t hd
  have he : ((A + f.mapMatrix (b • B)).submatrix e e).det ≠ 0 := by
    convert h using 2
    ext; simp
  exact ⟨b, by simpa only [Fintype.card_coe,hp] using minor_le _ e he⟩

theorem descend (f : F →+* K) (A : Matrix ι ι F) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι F) (hb : ∀ i, (B i)ᵀ = B i) (hr : ∀ i, (B i).rank ≤ Fintype.card F)
    (z : κ → K) (S : Finset κ) :
    ∃ b : κ → F, (f.mapMatrix A + ∑ i ∈ S, liftB f (B i) (z i)).rank ≤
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
abbrev Poly (F κ : Type) [Field F] := MvPolynomial κ F
abbrev Rat (F κ : Type) [Field F] := FractionRing (Poly F κ)

def pencil (A : Matrix ι ι F) (B : κ → Matrix ι ι F) (b : κ → F) :=
  A + ∑ i, b i • B i

def poly (A : Matrix ι ι F) (B : κ → Matrix ι ι F) : Matrix ι ι (Poly F κ) :=
  C.mapMatrix A + ∑ i, liftB C (B i) (X i)

def generic (A : Matrix ι ι F) (B : κ → Matrix ι ι F) :=
  (algebraMap (Poly F κ) (Rat F κ)).mapMatrix (poly A B)

theorem mapPoly {L : Type} [Field L] (g : Poly F κ →+* L)
    (A : Matrix ι ι F) (B : κ → Matrix ι ι F) :
    g.mapMatrix (poly A B) =
    (g.comp C).mapMatrix A + ∑ i, liftB (g.comp C) (B i) (g (X i)) := by
  rw [poly, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ext j k
  simp [liftB,bend,vecMulVec]

theorem evaluation (A : Matrix ι ι F) (B : κ → Matrix ι ι F) (b : κ → F) :
    (eval b).mapMatrix (poly A B) = pencil A B b := by
  rw [mapPoly]
  have h : (eval b).comp C = RingHom.id F := by ext; simp
  simp only [h, eval_X]
  unfold pencil
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact onField (RingHom.id F) (B i) (b i)

theorem specializes (A : Matrix ι ι F) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι F) (hb : ∀ i, (B i)ᵀ = B i) (b : κ → F) :
    (pencil A B b).rank ≤ (generic A B).rank := by
  have hs : (pencil A B b)ᵀ = pencil A B b := by simp [pencil, transpose_sum, ha, hb]
  obtain ⟨P,hp,hd⟩ := principal _ hs
  let e := (Subtype.val : ↥P → ι)
  let g := algebraMap (Poly F κ) (Rat F κ)
  have h : ((generic A B).submatrix e e).det ≠ 0 := by
    change (g.mapMatrix ((poly A B).submatrix e e)).det ≠ 0
    rw [← RingHom.map_det, map_ne_zero_iff g (IsFractionRing.injective _ _)]
    intro hz
    apply hd
    rw [← evaluation]
    change ((eval b).mapMatrix ((poly A B).submatrix e e)).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  simpa only [Fintype.card_coe,hp] using minor_le _ e h

theorem evenMaxRank (A : Matrix ι ι F) (ha : Aᵀ = A)
    (B : κ → Matrix ι ι F) (hb : ∀ i, (B i)ᵀ = B i) (hr : ∀ i, (B i).rank ≤ Fintype.card F) :
    IsGreatest (Set.range fun b => (pencil A B b).rank) (generic A B).rank := by
  let g := algebraMap (Poly F κ) (Rat F κ)
  obtain ⟨b,h⟩ := descend (g.comp C) A ha B hb hr (fun i => g (X i)) Finset.univ
  have hu := specializes A ha B hb
  refine ⟨⟨b, (hu b).antisymm ?_⟩, ?_⟩
  · rw [generic, mapPoly]
    exact h
  · rintro _ ⟨c,rfl⟩
    exact hu c

end Char2Symplectic.Even
