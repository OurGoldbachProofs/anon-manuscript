import CondensedZenith.FakeSignal

/-! Cost inequalities for the rectangular restrictions. All exponents
are measured relative to the cardinality of one block. -/

noncomputable section
namespace CondensedZenith.Fake

def aspect (c : ℝ) := 2*c/(1+2*c)

def slope (c : ℝ) := c*(1+2*c)+1/2

def entropy (c x : ℝ) := aspect c * x*(1-x)

def surplus (c a x : ℝ) := c*(entropy c x + x) - a

def amplitude (c x e : ℝ) := aspect c * x^2/2 - e

def load (c a x e : ℝ) := entropy c x + 2*surplus c a x + 2*e

def paid (c a e : ℝ) : Prop := 2*c^3 ≤ slope c * (a-e)

theorem price_identity {c : ℝ} (hc : 0 ≤ c) (a x e : ℝ) :
    (1+2*c) * slope c * (c*load c a x e-a-amplitude c x e) +
      2*c*(slope c*x-c*(1+2*c))^2 =
    (1+2*c)^2 * (2*c^3-slope c*(a-e)) := by
  have hd : 0 < 1+2*c := by positivity
  unfold load amplitude surplus entropy aspect slope
  field_simp
  ring

theorem price {c a e : ℝ} (hc : 0 ≤ c) (hp : paid c a e) (x : ℝ) :
    c * load c a x e ≤ a + amplitude c x e := by
  have hs := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+2*c)) (sub_nonpos.mpr hp)
  rw [← price_identity hc a x e] at hs
  have h := le_trans (le_add_of_nonneg_right
    (mul_nonneg (show 0 ≤ 2*c by positivity) (sq_nonneg (slope c*x-c*(1+2*c))))) hs
  have ht : 0 < (1+2*c) * slope c := by unfold slope; positivity
  have he := nonpos_of_mul_nonpos_right h ht
  linarith only [he]

def paired (c a x e : ℝ) : Prop :=
  let R := surplus c a x
  let s := amplitude c x e
  let count := 2*(R-s)
  let h := entropy c x
  let rows := h + aspect c * x^2 + count
  R < s ∨ (0 ≤ count ∧ R-count/2 = s ∧
    h + 2*R ≤ rows ∧ rows = load c a x e ∧ c*rows ≤ a + s)

theorem all_levels {c a e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hp : paid c a e) (x : ℝ) : paired c a x e := by
  unfold paired
  dsimp
  by_cases h : surplus c a x < amplitude c x e
  · exact Or.inl h
  have heq : entropy c x + aspect c*x^2 + 2*(surplus c a x-amplitude c x e) =
      load c a x e := by unfold load amplitude; ring
  right
  rw [heq]
  exact ⟨by linarith,by ring,by unfold load; linarith, rfl, price hc hp x⟩

def endpoint : ℝ := 46281/50000

def param : ℝ := 2 - 1 / endpoint

theorem constants :
    9/10 < (23:ℝ)/25 ∧ 23/25 < endpoint ∧ endpoint < 1 ∧
    0 < param ∧ param < 1 ∧ aspect param = 85124/131405 ∧
    paid param (1/2) (1/10000000) := by
  norm_num [endpoint,param,aspect,paid,slope]

theorem endpoint_budget (x e : ℝ) (he : 0 ≤ e) (hu : e ≤ 1/10000000) :
    paired param (1/2) x e := by
  refine all_levels (by norm_num [param,endpoint]) he ?_ _
  unfold paid param endpoint slope
  norm_num
  linarith only [hu]

theorem unit_budget {a e : ℝ} (he : 0 ≤ e) (ha : 4/7+e ≤ a) (x : ℝ) :
    paired 1 a x e := by
  refine all_levels zero_le_one he ?_ _
  unfold paid slope
  linarith

theorem finite_unit :
    (11:ℝ)/7 < 157143/100000 ∧ (157143:ℝ)/100000 < 8/5 ∧
    ∀ x e : ℝ, 0 ≤ e → e ≤ 1/1000000 → paired 1 (57143/100000) x e := by
  refine ⟨by norm_num,by norm_num,fun x e he hu => unit_budget he ?_ x⟩
  linarith

end CondensedZenith.Fake
