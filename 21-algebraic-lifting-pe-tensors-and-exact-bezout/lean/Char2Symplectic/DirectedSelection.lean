import Char2Symplectic.HigherSymplectic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Graph
open Matrix Selection
variable {ι κ F K : Type} [Field K] [Fintype ι] [Fintype κ]

abbrev V (ι K : Type) := ι → K

def pairing (J : Matrix ι ι K) (x y : V ι K) := x ⬝ᵥ J *ᵥ y

def row (W : Matrix κ κ K) (i : κ) (v : κ → V ι K) := ∑ j, W i j • v j

def omega (J : Matrix ι ι K) (W : Matrix κ κ K) (e : κ → K)
    (v w : κ → V ι K) : K :=
  ∑ i, (pairing J (v i) (row W i w) + pairing J (row W i v) (w i) +
    e i * pairing J (v i) (w i))

structure Data (ι κ K : Type) [Field K] [Fintype ι] [Fintype κ] where
  J : Matrix ι ι K
  W : Matrix κ κ K
  e : κ → K
  C : κ → V ι K ≃ₗ[K] V ι K
  A : κ → Matrix ι ι K
  L : Submodule K (κ → V ι K)

variable (D : Data ι κ K)

def X (i : κ) : D.L →ₗ[K] V ι K where
  toFun v := D.C i (v.val i)
  map_add' v w := by simp
  map_smul' t v := by simp

def output (i : κ) : D.L →ₗ[K] V ι K where
  toFun v := D.C i (row D.W i v.val)
  map_add' v w := by simp [row,smul_add,Finset.sum_add_distrib]
  map_smul' t v := by simp [row,Finset.smul_sum,smul_comm (D.W i _) t]

def Z (i : κ) : D.L →ₗ[K] V ι K :=
  D.J.mulVecLin.comp (output D i + (D.A i).mulVecLin.comp (X D i))

theorem faithful (v : D.L) (hv : ∀ i, X D i v = 0) : v = 0 := by
  apply Subtype.ext
  funext i
  exact (D.C i).map_eq_zero_iff.mp (hv i)

variable [DecidableEq ι]

theorem below [Fintype K] (B : κ → Matrix ι ι K) (hb : ∀ i, (B i).det ≠ 0)
    (hr : Fintype.card ι < Fintype.card K) : ∃ z, Success (X D) (Z D) B z :=
  subcritical _ _ _ (faithful D) hb hr

variable [CharP K 2]

omit [DecidableEq ι] [CharP K 2] in
theorem isotropic (hj : D.Jᵀ = D.J)
    (hc : ∀ i x y, pairing D.J (D.C i x) (D.C i y) = pairing D.J x y)
    (ha : ∀ i x y, pairing D.J x (D.A i *ᵥ y) + pairing D.J (D.A i *ᵥ x) y =
      D.e i * pairing D.J x y)
    (hl : ∀ v ∈ D.L, ∀ w ∈ D.L, omega D.J D.W D.e v w = 0) (v w : D.L) :
    ∑ i, (X D i v ⬝ᵥ Z D i w + Z D i v ⬝ᵥ X D i w) = 0 := by
  refine Eq.trans ?_ (hl v v.property w w.property)
  apply Finset.sum_congr rfl
  intro i _
  change _ ⬝ᵥ D.J *ᵥ (output D i w + D.A i *ᵥ X D i w) +
    D.J *ᵥ (output D i v + D.A i *ᵥ X D i v) ⬝ᵥ X D i w = _
  rw [← symPair hj,mulVec_add,dotProduct_add,add_dotProduct,add_add_add_comm]
  change pairing D.J (X D i v) (output D i w) + pairing D.J (output D i v) (X D i w) +
    (pairing D.J (X D i v) (D.A i *ᵥ X D i w) +
      pairing D.J (D.A i *ᵥ X D i v) (X D i w)) = _
  rw [ha]
  simp only [X,output,LinearMap.coe_mk,AddHom.coe_mk,hc]

/-- With an invertible J the syndrome equation is precisely graph membership. -/
theorem graphEquation (hj : D.J.det ≠ 0) (i : κ) (v : D.L) (P S : Matrix ι ι K)
    (hp : D.J * (P - D.A i) = S) :
    Z D i v + S *ᵥ X D i v = 0 ↔ output D i v = P *ᵥ X D i v := by
  rw [← hp,← mulVec_mulVec,sub_mulVec]
  change D.J *ᵥ (output D i v + D.A i *ᵥ X D i v) + _ = 0 ↔ _
  rw [← mulVec_add,add_add_sub_cancel,← D.J.mulVec_zero,(mulVec_injective_of_det_ne_zero hj).eq_iff]
  constructor
  · intro h
    funext j; exact CharTwo.add_eq_zero.mp (congrFun h j)
  intro h
  rw [h]; funext j; exact CharTwo.add_self_eq_zero _

theorem directed [Field F] [Fintype F] (f : F →+* K)
    (hj : D.Jᵀ = D.J)
    (hc : ∀ i x y, pairing D.J (D.C i x) (D.C i y) = pairing D.J x y)
    (ha : ∀ i x y, pairing D.J x (D.A i *ᵥ y) + pairing D.J (D.A i *ᵥ x) y =
      D.e i * pairing D.J x y)
    (hl : ∀ v ∈ D.L, ∀ w ∈ D.L, omega D.J D.W D.e v w = 0)
    (B : κ → Matrix ι ι K) (d : κ → ι → K)
    (hb : ∀ i, (B i)ᵀ = B i) (hd : ∀ i j, d i j ^ 2 = B i j j)
    (hr : Fintype.card ι ≤ Fintype.card F) :
    (∃ z, LiftSuccess (X D) (Z D) B d (Fintype.card F) z) ↔
      ∃ a : κ → F, Success (X D) (Z D) B (f ∘ a) :=
  transfer _ _ _ _ f (isotropic D hj hc ha hl) hb hd hr

end Char2Symplectic.Graph
