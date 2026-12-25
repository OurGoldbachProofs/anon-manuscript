import TwistCompatibility.Genus2.Local.StarEquations

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family Matrix
local notation "𝔹" => ZMod 2
abbrev RootData := Matrix (Fin 6) (Fin 6) 𝔹

/-- Column j uses the classes of aⱼ − aᵢ, completing the diagonal with the
coefficient bit and the sum of the other entries in that column. -/
def rootMatrix (c : RootData) (a : 𝔹) : RootData :=
  c + Matrix.diagonal (fun j => a + ∑ i, c i j)

theorem root_offdiag (c : RootData) (a : 𝔹) {i j : Fin 6} (h : i ≠ j) :
    rootMatrix c a i j = c i j := by simp [rootMatrix,h]

theorem root_diag (c : RootData) (a : 𝔹) (i : Fin 6) :
    rootMatrix c a i i = c i i + (a + ∑ k, c k i) := by simp [rootMatrix]

theorem column_sum (c : RootData) (a : 𝔹) (j : Fin 6) :
    ∑ i, rootMatrix c a i j = a := by
  simp [rootMatrix,Matrix.diagonal_apply,Finset.sum_add_distrib]
  grind

theorem root_even (c : RootData) (a : 𝔹) (x : EvenWords) :
    (rootMatrix c a).mulVecLin x.val ∈ EvenWords := by
  have hx : (∑ i, x.val i) = 0 := x.property
  change (∑ i, ∑ j, rootMatrix c a i j * x.val j) = 0
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,column_sum,← Finset.mul_sum,hx,mul_zero]

def onEven (c : RootData) (a : 𝔹) : EvenWords →ₗ[𝔹] EvenWords :=
  ((rootMatrix c a).mulVecLin.comp EvenWords.subtype).codRestrict EvenWords (root_even c a)

theorem onEven_apply (c : RootData) (a : 𝔹) (x : EvenWords) :
    (onEven c a x).val = rootMatrix c a *ᵥ x.val := rfl

/-- The induced root-difference map, evaluated on the normalized representative. -/
def rootMap (c : RootData) (a : 𝔹) : V →ₗ[𝔹] V :=
  cut.comp ((onEven c a).comp liftEven)

theorem rootMap_apply (c : RootData) (a : 𝔹) (x : V) :
    rootMap c a x = cut (onEven c a (canon x)) := rfl

/-- Reversing a nonzero difference multiplies it by −1. -/
def reversed (c : RootData) (ε : 𝔹) : Prop := ∀ i j, i ≠ j → c i j + c j i = ε

def ones : RootData := Matrix.of (fun _ _ => 1)

theorem transpose_sum {c : RootData} {ε : 𝔹} (hc : reversed c ε) (a : 𝔹) :
    (rootMatrix c a)ᵀ + rootMatrix c a = ε • ((1 : RootData) + ones) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [ones,CharTwo.add_self_eq_zero]
  · simp [root_offdiag _ _ h,root_offdiag _ _ (Ne.symm h),h,ones,hc _ _ (Ne.symm h)]

theorem even_ones (x : EvenWords) : ones *ᵥ x.val = 0 := by
  have hx : (∑ i, x.val i) = 0 := x.property
  funext i
  simp [ones,Matrix.mulVec,dotProduct,hx]

theorem root_skew {c : RootData} {ε : 𝔹} (hc : reversed c ε) (a : 𝔹) (x y : V) :
    weil (rootMap c a x) y + weil x (rootMap c a y) = ε * weil x y := by
  have hx : weil (rootMap c a x) y =
      (rootMatrix c a *ᵥ (canon x).val) ⬝ᵥ (canon y).val := by
    rw [rootMap_apply,← cut_canon y,weil_quotient,cut_canon]
    rfl
  have hy : weil x (rootMap c a y) =
      (canon x).val ⬝ᵥ (rootMatrix c a *ᵥ (canon y).val) := by
    rw [rootMap_apply,← cut_canon x,weil_quotient,cut_canon]
    rfl
  rw [hx,hy,← Matrix.vecMul_transpose,← Matrix.dotProduct_mulVec,← dotProduct_add,
    ← Matrix.add_mulVec,transpose_sum hc,Matrix.smul_mulVec,Matrix.add_mulVec,
    Matrix.one_mulVec,even_ones,add_zero,dotProduct_smul]
  rfl

theorem root_increment (c : RootData) (a z : 𝔹) :
    rootMatrix c (a+z) = rootMatrix c a + z • (1 : RootData) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [root_diag]
    abel
  · simp [root_offdiag _ _ h,h]

theorem twist_change (c : RootData) (a z : 𝔹) (x : V) :
    rootMap c (a + z) x = rootMap c a x + z • x := by
  have hv : onEven c (a+z) (canon x) = onEven c a (canon x) + z • canon x := by
    apply Subtype.ext
    rw [onEven_apply,root_increment,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  rw [rootMap_apply,hv,map_add,map_smul,cut_canon,rootMap_apply]

theorem S_flip (c : RootData) (a : 𝔹) : rootMap c (a + 1) = rootMap c a + LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [twist_change]

/-- Valuation labels are supported on the disjoint paired edges. -/
def mate : Fin 6 → Fin 6 := ![1,0,3,2,5,4]

def pairIndex : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

def valuationLabels (d : Bits) : RootData :=
  Matrix.of fun i j => if i = mate j then d (pairIndex j) else 0

theorem valuation_symm (d : Bits) (i j : Fin 6) :
    valuationLabels d i j = valuationLabels d j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem valuation_row (d : Bits) (a : 𝔹) (x : Word) (i : Fin 6) :
    (rootMatrix (valuationLabels d) a *ᵥ x) i =
      a * x i + d (pairIndex i) * (x i + x (mate i)) := by
  have h : (valuationLabels d *ᵥ x) i = d (pairIndex i) * x (mate i) := by
    change (∑ j, valuationLabels d i j * x j) = _
    simp_rw [valuation_symm d i]
    simp [valuationLabels,ite_mul]
  rw [rootMatrix,Matrix.add_mulVec,Pi.add_apply,h,Matrix.mulVec_diagonal]
  simp [valuationLabels]
  ring

theorem root_valuation (d : Bits) (t : 𝔹) (x : V) :
    rootMap (valuationLabels d) t x = t • x + N d x := by
  rw [rootMap_apply,N_combine,combine_coordinates]
  funext i
  change (rootMatrix (valuationLabels d) t *ᵥ binary x) (i.castAdd 2) +
    (rootMatrix (valuationLabels d) t *ᵥ binary x) 5 = _
  rw [valuation_row,valuation_row]
  fin_cases i <;> simp [pairIndex,mate,binary,b,weil_matrix,dotProduct,Fin.sum_univ_succ]
    <;> grind

theorem R_from_roots (d : Bits) : rootMap (valuationLabels d) 1 = LinearMap.id + N d := by
  apply LinearMap.ext
  intro x
  simp [root_valuation]

end TwistCompatibility.Genus2.Local.Star
