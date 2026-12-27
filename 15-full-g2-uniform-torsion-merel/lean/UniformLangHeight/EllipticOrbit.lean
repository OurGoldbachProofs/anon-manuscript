import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.EllipticOrbit

variable {X : Type*}

/-- The degree-four small-point count in a minimizing rational frame. -/
def SmallCount (height : X → ℝ) (a M : ℝ) (B : ℕ) : Prop :=
  ∀ T : Finset X, (∀ x ∈ T, height x ≤ a*M) → T.card ≤ B

/-- Quotients of the first positive multiples of a point of infinite order. -/
def Multiples (height : X → ℝ) (x : ℕ → X) (u : ℝ) : Prop :=
  Function.Injective x ∧ ∀ i, height (x i) = 2*((i:ℝ)+1)^2*u

theorem quadraticLoss {height : X → ℝ} {a M u : ℝ} {B : ℕ} {x : ℕ → X}
    (hc : SmallCount height a M B) (hx : Multiples height x u) (hu : 0 ≤ u) :
    a*M < 2*((B:ℝ)+1)^2*u := by
  classical
  by_contra! h
  let S := Finset.range (B+1)
  have hs := hc (S.image x) (by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi' : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hx.2]
    refine le_trans ?_ h
    have : (i:ℝ) ≤ B := by exact_mod_cast hi'
    gcongr)
  rw [Finset.card_image_of_injective _ hx.1, Finset.card_range] at hs
  exact (Nat.not_succ_le_self B) hs

theorem torsionCount {height : X → ℝ} {a M : ℝ} {B : ℕ}
    (hc : SmallCount height a M B) (ha : 0 ≤ a*M)
    {Y : Type*} (T : Finset Y) (π : Y → X) [DecidableEq X]
    (hz : ∀ y ∈ T, height (π y) = 0)
    (ht : ∀ x ∈ T.image π, (T.filter fun y => π y = x).card ≤ 2) :
    T.card ≤ 2*B := by
  refine (T.card_le_mul_card_image 2 ht).trans (Nat.mul_le_mul_left 2 (hc _ ?_))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact (hz y hy).le.trans ha

/-- Entries are heights of the cross ratio, invariant, standard model,
transported point, marked model, minimal discriminant and Hodge line. -/
structure Entries where
  cross : ℝ
  j : ℝ
  model : ℝ
  x : ℝ
  y : ℝ
  marked : ℝ
  delta : ℝ
  falt : ℝ

def WeierstrassBounds (e : Entries) (M u : ℝ) : Prop :=
  e.cross ≤ 28*M+2 ∧ e.j ≤ 6*e.cross+12 ∧
  e.model ≤ 4*e.j+20 ∧ e.x ≤ 8*u+7*(3*e.model+11) ∧
  2*e.y ≤ 3*e.x+e.model+2 ∧ e.marked ≤ e.model+10*e.x+10*e.y ∧
  e.delta ≤ 15*e.marked+7 ∧ 12*e.falt ≤ e.delta+e.j+100

def target (e : Entries) : ℝ := max (max 1 e.j) (max e.delta e.falt)

theorem heightBudget {M u : ℝ} {e : Entries} (hm : 1 ≤ M) (hu : 0 ≤ u)
    (h : WeierstrassBounds e M u) : target e ≤ 4000*u+7000000*M := by
  obtain ⟨hl,hj,h0,hx,hy,ha,hd,hf⟩ := h
  have hj' : e.j ≤ 200*M := by linarith only [hl,hj,hm]
  have hm' : e.model ≤ 820*M := by linarith only [h0,hj',hm]
  have hx' : e.x ≤ 8*u+18000*M := by linarith only [hx,hm',hm]
  have ha' : e.marked ≤ 200*u+455000*M := by linarith only [ha,hy,hx',hm',hm]
  have hd' : e.delta ≤ 3000*u+6825000*M+7 := by linarith only [hd,ha']
  exact max_le (max_le (by linarith only [hm,hu]) (by linarith only [hj',hm,hu]))
    (max_le (by linarith only [hd',hu,hm]) (by linarith only [hf,hj',hd',hm,hu]))

noncomputable def cost (B : ℕ) (a : ℝ) : ℝ := 4000+7000000*(2*((B:ℝ)+1)^2/a)

theorem ellipticGap {height : X → ℝ} {a M u : ℝ} {B : ℕ} {x : ℕ → X}
    (hc : SmallCount height a M B) (hx : Multiples height x u)
    (hu : 0 ≤ u) (hm : 1 ≤ M) (ha : 0 < a)
    {e : Entries} (he : WeierstrassBounds e M u) :
    target e / cost B a ≤ u := by
  have hw := quadraticLoss hc hx hu
  have hM : M ≤ 2*((B:ℝ)+1)^2/a*u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm M]
    exact hw.le
  unfold cost
  apply (div_le_iff₀ (by positivity : 0 < 4000+7000000*(2*((B:ℝ)+1)^2/a))).mpr
  linarith only [heightBudget hm hu he,hM]

end UniformLangHeight.EllipticOrbit

#print axioms UniformLangHeight.EllipticOrbit.quadraticLoss
#print axioms UniformLangHeight.EllipticOrbit.torsionCount
#print axioms UniformLangHeight.EllipticOrbit.heightBudget
#print axioms UniformLangHeight.EllipticOrbit.ellipticGap
