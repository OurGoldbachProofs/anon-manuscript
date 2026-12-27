module
public import CubicTwistsAndSumOfTwoCubes.CtcWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open Finset

/-- Logarithms of cubic residue symbols. The selected primitive third root is w. -/
def residueLog (p w a : ℕ) : ZMod 3 :=
  if a^((p-1)/3)%p=1 then 0 else if a^((p-1)/3)%p=w then 1 else 2

/-- Row for a place with exponent e and vector of unit logarithms L. -/
def row {I : Type} [Fintype I] (i : I) (e L x : I → ZMod 3) : ZMod 3 :=
  e i * (L ⬝ᵥ x) - x i * (L ⬝ᵥ e)

lemma row_diagonal {I : Type} [Fintype I] (i : I) (e L : I → ZMod 3) :
    row i e L e = 0 := by simp [row]

lemma row_add {I : Type} [Fintype I] (i : I) (e L x y : I → ZMod 3) :
    row i e L (x+y) = row i e L x + row i e L y := by
  simp only [row,Pi.add_apply,dotProduct_add]
  ring

lemma row_at_anchor {I : Type} [Fintype I] [DecidableEq I] (i q : I)
    {a : ZMod 3} (ha : a ≠ 0) (x : I → ZMod 3) :
    row i 1 (Pi.single q a) x = 0 ↔ x i = x q := by
  simp only [row, Pi.one_apply, single_dotProduct, one_mul, mul_one, sub_eq_zero]
  rw [mul_comm (x i), mul_right_inj' ha,eq_comm]

/-- After subtracting the anchor coordinate, the extra rows are diagonal. -/
def padMatrix (t r h : ℕ) (logs : Vector3 h) : Space t r × Vector3 h →+ Vector3 h where
  toFun v i := logs i * v.2 i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

lemma pad_kernel {t r h : ℕ} (logs : Vector3 h) (good : ∀ i, logs i ≠ 0)
    (v : Space t r × Vector3 h) : v ∈ (padMatrix t r h logs).ker ↔ v.2 = 0 := by
  rw [AddMonoidHom.mem_ker]
  change (fun i => logs i * v.2 i) = 0 ↔ _
  constructor
  · intro he
    funext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left (good i)
  · intro he; funext i; simp [he]

def padEquiv (t r h : ℕ) (logs : Vector3 h) (good : ∀ i, logs i ≠ 0) :
    ↥(padMatrix t r h logs).ker ≃+ Space t r where
  toFun x := x.val.1
  invFun x := ⟨(x,0),(pad_kernel logs good _).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((pad_kernel logs good _).mp x.property).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem padded_orders (t r h : ℕ) (logs : Vector3 h) (good : ∀ i, logs i ≠ 0) :
    Nat.card (padMatrix t r h logs).ker = 3^(2*t+r) ∧
    Nat.card (ZMod 3 × ↥(padMatrix t r h logs).ker) = 3^(2*t+r+1) ∧
    Nat.card (padMatrix t r h logs).range = 3^h := by
  have hc := (Nat.card_congr (padEquiv t r h logs good).toEquiv).trans (space_card t r)
  refine ⟨hc,by rw [Nat.card_prod,Nat.card_zmod,hc,pow_succ,mul_comm],?_⟩
  have hr : (padMatrix t r h logs).range = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨(0,fun i => x i / logs i),?_⟩
    funext i
    exact mul_div_cancel₀ (x i) (good i)
  rw [hr,AddSubgroup.card_top,vector_card]

theorem local_examples : residueLog 7 2 2 = 2 ∧ residueLog 7 2 3 = 1 ∧
    residueLog 7 2 6 = 0 ∧ residueLog 19 7 2 = 1 := by decide +kernel

end CubicTwistsAndSumOfTwoCubes
