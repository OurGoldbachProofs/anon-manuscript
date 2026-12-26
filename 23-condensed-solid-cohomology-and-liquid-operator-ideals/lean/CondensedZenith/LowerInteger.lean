import CondensedZenith.LowerPrimitive

/-! Verification of an integer cut by a finite family of signed rectangles. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset
open scoped Classical

abbrev Code := I → Fin 3
def digit (u : Code) (i : I) : ℤ := (u i).val - (1 : ℤ)
def decode (u : Code) : Vec := fun i => digit u i
def weightNumerator (i : I) : ℤ := ![148189,76428,87691,87691] i ^ 2
def baseCost (u : Code) : ℤ := ∑ i, weightNumerator i * |digit u i|
def signMatrix (i j : I) : ℤ := if i = 0 ∨ j = 0 ∨ i = j then 1 else -1

structure Form where
  table : I → I → ℤ
  offset : I → ℤ
  coeff : I → ℤ

def translated (a : Form) : Test :=
  ⟨Matrix.of fun i j => (a.table i j : ℝ) * H i j,
    fun i => a.offset i,fun i => a.coeff i⟩

def amplitude (a : Form) (k : I) (u v : Code) : ℤ :=
  ∑ i, ∑ j, (a.table i j + a.offset k) * signMatrix i j * (digit u i * digit v j)

def rightSide (a : Form) : ℤ := (∑ i, ∑ j, a.table i j) + 4 * ∑ k, a.offset k

def codeTests (R : Region) (a : Form) := ∀ (k : I) (u v : Code),
  atomRay (R k false) (decode u) → atomRay (R k true) (decode v) →
  |amplitude a k u v| * 87691^4 ≤ a.coeff k * (baseCost u * baseCost v)

def restrictedCodes (R : Region) := ∀ k b x, R k b x → trinary x

lemma wholeCodes : restrictedCodes whole := fun _ _ _ h => h

lemma branchCodes {R : Region} (h : restrictedCodes R) (g : Gate) (b : Bool) :
    restrictedCodes (restrict R g b) := fun _ _ _ hv => h _ _ _ hv.1

lemma codeOf {x : Vec} (h : trinary x) : ∃ u : Code, x = decode u := by
  have he (i : I) : ∃ a : Fin 3, x i = ((a.val:ℤ) - 1 : ℤ) := by
    rcases h i with hm|hz|hp
    · exact ⟨0,by norm_num [hm]⟩
    · exact ⟨1,by norm_num [hz]⟩
    exact ⟨2,by norm_num [hp]⟩
  choose u hu using he
  exact ⟨u,funext hu⟩

lemma atomCode {R : Region} (h : restrictedCodes R) {k : I} {b : Bool}
    {x : Vec} (ha : atomRay (R k b) x) : ∃ u : Code, x = decode u := by
  apply codeOf
  rcases ha.2.2.1 with hv|hv
  · exact h k b x hv
  intro i
  have hc := h k b _ hv i
  simp only [Pi.neg_apply] at hc
  rcases hc with h₁|h₁|h₁
  · right; right; linarith only [h₁]
  · right; left; linarith only [h₁]
  left; linarith only [h₁]

lemma scaledCost (u v : Code) :
    bill (decode u) (decode v) * 87691^4 = ((baseCost u * baseCost v : ℤ) : ℝ) := by
  have hw (i : I) : (weightNumerator i : ℝ) = wt i * 87691^2 := by
    fin_cases i <;> norm_num [weightNumerator,wt,rad]
  rw [priceExpansion]
  unfold baseCost
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [decode,hw]
  ring

lemma amplitudeEq (a : Form) (k : I) (u v : Code) :
    (amplitude a k u v : ℝ) =
      probe (multiplier (translated a) k) (decode u) (decode v) := by
  unfold amplitude probe
  push_cast
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : (signMatrix i j : ℝ) = H i j := by simp [signMatrix,H]
  rw [he]
  simp only [multiplier,translated,Matrix.of_apply,decode]
  ring

lemma rhsEq (a : Form) : (cut (translated a)).rhs = rightSide a := by
  simp only [translated,cut,Matrix.of_apply,rightSide]
  push_cast
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [H]
  split <;> ring

theorem integerCut {R : Region} (hr : restrictedCodes R) {a : Form} (h : codeTests R a) :
    authorized R (translated a) := by
  apply primitiveAuthorized
  intro k x y hx hy
  obtain ⟨u,rfl⟩ := atomCode hr hx
  obtain ⟨v,rfl⟩ := atomCode hr hy
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 87691^4)
  rw [← amplitudeEq,mul_assoc,scaledCost]
  change _ ≤ (a.coeff k : ℝ) * _
  exact_mod_cast h k u v hx hy

end CondensedZenith.Anisotropic
