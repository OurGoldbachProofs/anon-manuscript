import TwistCompatibility.Genus2.Local.Blocks
import TwistCompatibility.Genus2.Local.StarForm

noncomputable section
namespace TwistCompatibility.Genus2.Local.Edge
open Family Module TwistCompatibility.Genus2.Local.Star
local notation "𝔹" => ZMod 2

/-- Coordinates in the even parts of (a₀,a₁,a₂) and (∞,b,c). -/
def dissect (x : V) : Pair × Pair :=
  (![x 1 + x 2,x 0 + x 2],![x 0 + x 1 + x 2,x 3])

def assemble (p : Pair × Pair) : V :=
  ![p.1 0 + p.2 0,p.1 1 + p.2 0,p.1 0 + p.1 1 + p.2 0,p.2 1]

def splitV : V ≃ₗ[𝔹] (Pair × Pair) where
  toFun := dissect
  invFun := assemble
  map_add' := by
    intro x y
    ext i <;> fin_cases i <;> simp [dissect] <;> abel
  map_smul' := by
    intro c x
    ext i <;> fin_cases i <;> simp [dissect,mul_add]
  left_inv := by intro x; ext i; fin_cases i <;> simp [dissect,assemble] <;> grind
  right_inv := by intro x; ext i <;> fin_cases i <;> simp [dissect,assemble] <;> grind

def planeForm (a b : Pair) : 𝔹 := a 0*b 1 + a 1*b 0

theorem orthogonal_split (x y : V) :
    weil x y = planeForm (splitV x).1 (splitV y).1 + planeForm (splitV x).2 (splitV y).2 := by
  simp [splitV,dissect,planeForm,weil_apply,pairing,binary,dotProduct,Fin.sum_univ_succ]
  grind

theorem orthogonal (a b : Pair) : weil (splitV.symm (a,0)) (splitV.symm (0,b)) = 0 := by
  rw [orthogonal_split]
  simp [planeForm]

def splitH : H ≃ₗ[𝔹] (Site × Site) where
  toFun x := (((splitV x.1).1,(splitV x.2).1),((splitV x.1).2,(splitV x.2).2))
  invFun p := (splitV.symm (p.1.1,p.2.1),splitV.symm (p.1.2,p.2.2))
  map_add' := by intros; simp
  map_smul' := by intros; simp
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def planeOdd (ε : 𝔹) (x y : Site) :=
  planeForm x.1 y.2 + planeForm x.2 y.1 + ε * planeForm x.1 y.1

theorem odd_split (ε : 𝔹) (x y : H) :
    oddForm ε x y = planeOdd ε (splitH x).1 (splitH y).1 +
      planeOdd ε (splitH x).2 (splitH y).2 := by
  rw [oddForm_apply]
  simp only [orthogonal_split,planeOdd,splitH,LinearEquiv.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk]
  ring

def together (A B : Space) := (A.prod B).map splitH.symm.toLinearMap

theorem together_iff (A B : Space) (x : H) :
    x ∈ together A B ↔ (splitH x).1 ∈ A ∧ (splitH x).2 ∈ B := by
  rw [together,Submodule.map_equiv_eq_comap_symm]
  exact Iff.rfl

theorem together_dimension (A B : Space) :
    finrank 𝔹 (together A B) = finrank 𝔹 A + finrank 𝔹 B := by
  rw [together,LinearEquiv.finrank_map_eq,(A.prodEquiv B).finrank_eq,Module.finrank_prod]

theorem intersections (A B C D : Space) :
    together A B ⊓ together C D = together (A ⊓ C) (B ⊓ D) := by
  ext x
  simp only [Submodule.mem_inf,together_iff]
  tauto

def inner (t : Bool) (l : ℕ) := t ^^ (l % 2 == 1)

theorem coefficient (d l : ℕ) :
    ((d + 3*l) % 2 == 1) = inner (d % 2 == 1) l := by
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hd with hd|hd <;> rcases hl with hl|hl <;> simp [inner,hd,hl] <;> omega

/-- Both local images use the very same unit bit. -/
def conditions (A B : Block) (t : Bool) (l : ℕ) (z : Bool) :=
  together (A.L (inner t l) z) (B.L t z)

theorem dimension_four (A B : Block) (t : Bool) (l : ℕ) (z : Bool) :
    finrank 𝔹 (conditions A B t l z) = 4 := by
  rw [conditions,together_dimension,dimension,dimension]

theorem edge_rank (A B : Block) (t : Bool) (l : ℕ) :
    updateRank (conditions A B t l false) (conditions A B t l true) =
      A.r (inner t l) + B.r t := by
  rw [updateRank,conditions,conditions,intersections,together_dimension]
  have h₁ := block_table A (inner t l)
  have h₂ := block_table B t
  omega

end TwistCompatibility.Genus2.Local.Edge
