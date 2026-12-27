import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.IsogenyQuotients

/-! Search on isomorphism classes. The finite subgroup encodings are subsets
of the rationally stable torsion module over a splitting field. -/
variable {A G T : Type*}

def MasserWustholz (related : A → A → Prop) (source target : G → A)
    (degree : G → ℕ) (budget : A → ℕ) : Prop :=
  ∀ a b, related a b → ∃ f, source f = a ∧ target f = b ∧
    0 < degree f ∧ degree f ≤ budget a

def QuotientByKernel (source target : G → A) (kernel : G → Finset T)
    (valid : A → Finset T → Prop) (quotient : A → Finset T → A)
    (related : A → A → Prop) : Prop :=
  (∀ f, valid (source f) (kernel f) ∧ quotient (source f) (kernel f) = target f) ∧
  ∀ a H, valid a H → related a (quotient a H)

def TorsionPool (source : G → A) (degree : G → ℕ) (kernel : G → Finset T)
    (torsion : A → ℕ → Finset T) : Prop :=
  ∀ f m, degree f ∣ m → kernel f ⊆ torsion (source f) m

def IsogenyVariation (source target : G → A) (degree : G → ℕ) (h : A → ℝ) : Prop :=
  ∀ f, |h (target f) - h (source f)| ≤ Real.log (degree f) / 2

def candidates [DecidableEq A] (valid : A → Finset T → Prop)
    [∀ a, DecidablePred (valid a)] (quotient : A → Finset T → A)
    (torsion : A → ℕ → Finset T) (budget : A → ℕ) (a : A) : Finset A :=
  ((torsion a (budget a).factorial).powerset.filter (valid a)).image (quotient a)

theorem enumerate [DecidableEq A] {related : A → A → Prop} {source target : G → A}
    {degree : G → ℕ} {budget : A → ℕ} {kernel : G → Finset T}
    {valid : A → Finset T → Prop} [∀ a, DecidablePred (valid a)]
    {quotient : A → Finset T → A} {torsion : A → ℕ → Finset T}
    (mw : MasserWustholz related source target degree budget)
    (q : QuotientByKernel source target kernel valid quotient related)
    (pool : TorsionPool source degree kernel torsion) (a b : A) :
    b ∈ candidates valid quotient torsion budget a ↔ related a b := by
  unfold candidates
  constructor
  · intro hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    exact q.2 a s (Finset.mem_filter.mp hs).2
  · intro rel
    obtain ⟨f, rfl, rfl, hp, hd⟩ := mw a b rel
    exact Finset.mem_image.mpr ⟨kernel f, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (pool f _ (Nat.dvd_factorial hp hd)), (q.1 f).1⟩, (q.1 f).2⟩

theorem count [DecidableEq A] (valid : A → Finset T → Prop)
    [∀ a, DecidablePred (valid a)] (quotient : A → Finset T → A)
    (torsion : A → ℕ → Finset T) (budget : A → ℕ) (a : A) :
    (candidates valid quotient torsion budget a).card ≤
      2 ^ (torsion a (budget a).factorial).card := by
  unfold candidates
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_powerset _))

theorem height_change {related : A → A → Prop} {source target : G → A}
    {degree : G → ℕ} {budget : A → ℕ} {h : A → ℝ}
    (mw : MasserWustholz related source target degree budget)
    (variation : IsogenyVariation source target degree h)
    {a b : A} (hr : related a b) :
    |h b - h a| ≤ Real.log (budget a) / 2 := by
  obtain ⟨f,rfl,rfl,hp,hb⟩ := mw a b hr
  exact (variation f).trans (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hb)) (by norm_num))

theorem least_polarization (existsPol : ℕ → Prop) [DecidablePred existsPol]
    (ample : ∃ n, 0 < n ∧ existsPol n) :
    ∃ n, 0 < n ∧ existsPol n ∧ ∀ d, 0 < d → existsPol d → n ≤ d := by
  exact ⟨Nat.find ample, (Nat.find_spec ample).1, (Nat.find_spec ample).2,
    fun _ hd hp => Nat.find_min' ample ⟨hd, hp⟩⟩

end EffectiveShafarevich.IsogenyQuotients

#print axioms EffectiveShafarevich.IsogenyQuotients.enumerate
#print axioms EffectiveShafarevich.IsogenyQuotients.count
#print axioms EffectiveShafarevich.IsogenyQuotients.height_change
#print axioms EffectiveShafarevich.IsogenyQuotients.least_polarization
