import TwistCompatibility.Elliptic.Private
import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Elliptic.Restoration
open TwistCompatibility.Upstream.Graph (Data pair row pair_row_left pair_row_right)
open Boundary (V F Pair form vec colE colF colH colC)
open Module

/-- Odd valuations, real signs and dyadic valuations. -/
abbrev X (k : ℕ) := (Fin k → Pair) × Pair × Pair

def pack (E B h c : Pair) : V :=
  ![E 0 + h 0, E 0 + h 0 + B 0, c 0, E 1 + h 1, E 1 + h 1 + B 1, c 1, h 0, h 1]

theorem unpack (E B h c : Pair) (a : ℕ) (ha : pack E B h c = vec a) :
    E = colE a ∧ B = colF a ∧ h = colH a ∧ c = colC a := by
  unfold colE colF colH colC
  rw [← ha]
  refine ⟨?_,?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [pack] <;> grind

variable {k : ℕ} (D : Data F k) (f : Fin k → F)

theorem row_add (l : Fin k → F) (v w : Fin k → Pair) :
    row l (v+w) = row l v + row l w := by
  simp [row,smul_add,Finset.sum_add_distrib]

theorem row_mul (l : Fin k → F) (v : Fin k → Pair) (r : F) :
    row l (r • v) = r • row l v := by
  simp [row,Finset.smul_sum,smul_comm _ r]

def out : X k →ₗ[F] V where
  toFun x := pack (row D.e x.1) (row f x.1) x.2.1 x.2.2
  map_add' x y := by
    ext i
    fin_cases i <;> simp [pack,row_add] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [pack,row_mul] <;> ring

def loc (i : Fin k) : X k →ₗ[F] Local where
  toFun x := (D.C i (x.1 i), D.C i (row (D.W i) x.1 + D.e i • x.2.1 + f i • x.2.2))
  map_add' x y := by
    simp [row_add,smul_add]
    abel
  map_smul' r x := by
    simp [row_mul,smul_add,smul_comm _ r]

theorem loc_unit (x : X k) (i : Fin k) :
    (loc D f i x).1 = 0 ↔ x.1 i = 0 := (D.C i).map_eq_zero_iff

theorem unroll (x : X k) (a : ℕ) (ha : out D f x = vec a) :
    row D.e x.1 = colE a ∧ row f x.1 = colF a ∧ x.2.1 = colH a ∧ x.2.2 = colC a :=
  unpack _ _ _ _ a ha

theorem out_zero (x : X k) (hv : x.1 = 0) (h : out D f x = 0) : x = 0 := by
  have hz := unroll D f x 0 (by rwa [Boundary.vec_zero])
  obtain ⟨_,_,ha,hb⟩ := hz
  exact Prod.ext hv (Prod.ext (ha.trans (show colH 0 = 0 by decide +kernel))
    (hb.trans (show colC 0 = 0 by decide +kernel)))

theorem splitTerm (x y : X k) (i : Fin k) :
    hilbert (D.e i) (loc D f i x) (loc D f i y) =
      D.contribution x.1 y.1 i + D.e i * pair (x.1 i) y.2.1 +
      D.e i * pair x.2.1 (y.1 i) + f i * pair (x.1 i) y.2.2 + f i * pair x.2.2 (y.1 i) := by
  simp only [hilbert,loc,LinearMap.coe_mk,AddHom.coe_mk,Data.contribution,D.symp]
  simp [pair]
  ring

theorem reciprocity (x y : X k) :
    ∑ i, hilbert (D.e i) (loc D f i x) (loc D f i y) = form (out D f x) (out D f y) := by
  simp only [splitTerm,Finset.sum_add_distrib, D.totalPair, ← pair_row_left, ← pair_row_right]
  simp [out,pack,form,pair]
  grind

abbrev Rules := ∀ i, Rule (D.e i)

def equations (R : Rules D) : X k →ₗ[F] Fin k → Pair :=
  LinearMap.pi fun i => (R i).test.comp (loc D f i)

def sol (R : Rules D) := LinearMap.ker (equations D f R)

theorem sol_iff (R : Rules D) (x : X k) :
    x ∈ sol D f R ↔ ∀ i, (R i).test (loc D f i x) = 0 := by
  rw [sol,LinearMap.mem_ker,funext_iff]
  rfl

def image (R : Rules D) := (sol D f R).map (out D f)
def defect (R : Rules D) :=
  finrank F (sol D f R ⊓ LinearMap.ker (out D f) : Submodule F (X k))

def score (R : Rules D) (L : Submodule F V) :=
  finrank F (sol D f R ⊓ L.comap (out D f) : Submodule F (X k))

theorem score_formula (R : Rules D) (L : Submodule F V) :
    score D f R L = defect D f R + finrank F (image D f R ⊓ L : Submodule F V) := by
  have hr := Genus2.restrictedRank (out D f) (sol D f R ⊓ L.comap (out D f))
  have hl : LinearMap.ker (out D f) ≤ L.comap (out D f) := fun x hx =>
    Submodule.mem_comap.mpr ((LinearMap.mem_ker.mp hx).symm ▸ L.zero_mem)
  have he : Submodule.map (out D f) (sol D f R ⊓ L.comap (out D f)) = image D f R ⊓ L := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hL⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hL⟩
    · rintro ⟨⟨x,hx,rfl⟩,hL⟩
      exact ⟨x,⟨hx,hL⟩,rfl⟩
  rw [inf_assoc,inf_eq_right.mpr hl,he,add_comm] at hr
  exact hr.symm

theorem isotropic (R : Rules D) : image D f R ≤ form.orthogonal (image D f R) := by
  rintro _ ⟨y,hy,rfl⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [← reciprocity]
  exact Finset.sum_eq_zero fun i _ =>
    (R i).iso _ _ ((sol_iff _ _ _ _).mp hx i) ((sol_iff _ _ _ _).mp hy i)

theorem half (R : Rules D) (h : defect D f R = 0) : finrank F (image D f R) = 4 := by
  have hu := Submodule.finrank_mono (isotropic D f R)
  rw [LinearMap.BilinForm.finrank_orthogonal Boundary.nonsingular,finrank_pi,Fintype.card_fin] at hu
  have hl := Genus2.restrictedRank (out D f) (sol D f R)
  change finrank F (image D f R) + defect D f R = finrank F (sol D f R) at hl
  have hr := (equations D f R).finrank_range_add_finrank_ker
  have hb := (LinearMap.range (equations D f R)).finrank_le
  rw [show LinearMap.ker (equations D f R) = sol D f R from rfl,Module.finrank_prod,
    Module.finrank_prod,finrank_pi,Fintype.card_fin] at hr
  omega

end TwistCompatibility.Elliptic.Restoration
