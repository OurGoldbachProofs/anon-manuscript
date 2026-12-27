module
public import LorentzianMatroidExpansion.MasonIndepLorentzian
public import LorentzianMatroidExpansion.MasonCounts
public import LorentzianMatroidExpansion.RecoverSupport

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {p : Table I}

/-- Apply k derivatives with the same direction. -/
def along (p : Table I) (v : Vec I) (k : ℕ) := mix p (List.replicate k v)

theorem Lorentzian.along {d k : ℕ} (hp : Lorentzian (d+k) p) {v : Vec I} (hv : ∀ i, 0 ≤ v i) :
    Lorentzian d (along p v k) := by
  induction k generalizing d with
  | zero => exact hp
  | succ k ih =>
    rw [LorentzianMatroidExpansion.along,List.replicate_succ,mix_cons]
    exact (ih (d := d+1) (by rw [show d+1+k=d+(k+1) by omega]; exact hp)).direction hv

theorem newton_entries {k m : ℕ} (hp : Lorentzian (m+2+k) p) (i : I)
    {v : Vec I} (hv : ∀ j, 0 ≤ v j) :
    along p v (k+2) (Multiset.replicate m i) *
    along p v k (Multiset.replicate (m+2) i) ≤
    along p v (k+1) (Multiset.replicate (m+1) i) ^ 2 := by
  let s := Multiset.replicate m i
  let q := along p v k
  have h : Lorentzian (m+2) q := hp.along hv
  have he := (h.test s (by simp [s])).af v (point i)
    (by rw [form_point]; exact h.nn _)
  have eq : form (hess q s) v v = deriv v (deriv v q) s := by
    simp only [form,hess,deriv,mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [Multiset.cons_swap a b]; ring
  have eq' : form (hess q s) v (point i) = deriv v q (i ::ₘ s) := by
    simp [form,hess,point,mul_ite,deriv,mul_comm]
  rw [eq,eq',form_point] at he
  simp only [along,List.replicate_succ,mix_cons,Multiset.replicate_succ]
  exact he

theorem ultra_scale {a b c : ℝ} (k m : ℕ)
    (h : ((↑(k+2).factorial : ℝ) * m.factorial * c) *
         ((↑k.factorial : ℝ) * (m+2).factorial * a) ≤
         ((↑(k+1).factorial : ℝ) * (m+1).factorial * b)^2) :
    (k+2 : ℝ)*(m+2)*a*c ≤ (k+1 : ℝ)*(m+1)*b^2 := by
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hm : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_mul_le_mul_left _ (show 0 < ((k.factorial : ℝ)*m.factorial)^2 *
      ((k:ℝ)+1) * ((m:ℝ)+1) by positivity)
  simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
  linarith only [h]

theorem weighted_mason (M : Matroid I) {w : Vec I} (hw : ∀ i, 0 ≤ w i)
    (k m : ℕ) (hn : k+m+2 = Fintype.card I) :
    (k+2 : ℝ)*(m+2)*independentMass M w k*independentMass M w (k+2) ≤
    (k+1 : ℝ)*(m+1)*independentMass M w (k+1)^2 := by
  have ha : ∀ i, 0 ≤ activity w i := by
    rintro (_|i)
    · exact le_rfl
    exact hw i
  have h := newton_entries (k := k) (m := m)
    (indepTable_lorentzian_of_le M (by omega)) none ha
  simp only [along,count_padded] at h
  exact ultra_scale k m h

open scoped Classical in
def independentCount (M : Matroid I) (k : ℕ) : ℕ :=
  ((univ.powersetCard k).filter fun s : Finset I => M.Indep (↑s : Set I)).card

omit [DecidableEq I] in
theorem unit_count (M : Matroid I) (k : ℕ) :
    independentMass M 1 k = (independentCount M k : ℝ) := by
  classical
  simp [independentMass,independentCount]

theorem mason (M : Matroid I) (k m : ℕ) (hn : k+m+2 = Fintype.card I) :
    (k+2)*(m+2)*independentCount M k*independentCount M (k+2) ≤
    (k+1)*(m+1)*independentCount M (k+1)^2 := by
  have h := weighted_mason M (w := 1) (fun _ => zero_le_one) k m hn
  simp only [unit_count] at h
  exact_mod_cast h

end LorentzianMatroidExpansion
