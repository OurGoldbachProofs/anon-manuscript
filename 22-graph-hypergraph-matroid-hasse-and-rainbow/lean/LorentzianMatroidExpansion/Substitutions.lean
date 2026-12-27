module
public import LorentzianMatroidExpansion.RecoverSupport

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I J : Type} [Fintype I]

theorem mix_perm (p : Table I) {vs ws : List (Vec I)} (h : vs.Perm ws) :
    mix p vs = mix p ws := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [mix_cons,mix_cons,ih]
  | swap x y l => exact deriv_comm _ _ _
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The columns are the images of new coordinate directions. -/
def pull (A : J → Vec I) (p : Table I) : Table J :=
  fun s => mix p (s.toList.map A) 0

theorem pull_cons (A : J → Vec I) (p : Table I) (i : J) (s : Multiset J) :
    pull A p (i ::ₘ s) = deriv (A i) (mix p (s.toList.map A)) 0 := by
  have e : (i ::ₘ s).toList.Perm (i :: s.toList) := Multiset.coe_eq_coe.mp (by
    change _ = i ::ₘ (↑s.toList : Multiset J)
    simp)
  unfold pull
  rw [mix_perm p (e.map A), List.map_cons, mix_cons]

theorem form_deriv (p : Table I) (x y : Vec I) :
    form (hess p 0) x y = deriv x (deriv y p) 0 := by
  simp only [form, hess, deriv, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Multiset.cons_swap i j]; ring

variable [Fintype J]

def imageVec (A : J → Vec I) (v : Vec J) : Vec I := fun i => ∑ j, v j * A j i

theorem deriv_pull (A : J → Vec I) (p : Table I) (v : Vec J) :
    deriv v (pull A p) = pull A (deriv (imageVec A v) p) := by
  funext s
  conv_lhs =>
    unfold deriv
    arg 2
    ext j
    rw [pull_cons]
  conv_rhs => rw [pull, mix_deriv]
  simp only [deriv, imageVec, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem mix_pull (A : J → Vec I) (p : Table I) (vs : List (Vec J)) :
    mix (pull A p) vs = pull A (mix p (vs.map (imageVec A))) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [mix_cons, ih, deriv_pull, List.map_cons, mix_cons]

theorem form_pull (A : J → Vec I) (p : Table I) (x y : Vec J) :
    form (hess (pull A p) 0) x y = form (hess p 0) (imageVec A x) (imageVec A y) := by
  rw [form_deriv, form_deriv, deriv_pull, deriv_pull]
  simp [pull,mix_nil]

variable [DecidableEq I] [DecidableEq J] {p : Table I} {d : ℕ}

theorem Lorentzian.change (hp : Lorentzian d p) {A : J → Vec I}
    (ha : ∀ i j, 0 ≤ A i j) : Lorentzian d (pull A p) := by
  apply lorentzian_iff.mpr
  constructor
  · intro s
    apply hp.nn.mix _ _
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact ha i
  intro vs hvs hv
  rw [mix_pull]
  have en : ∀ u ∈ vs.map (imageVec A), ∀ i, 0 ≤ u i := by
    intro u hu i
    obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hu
    exact sum_nonneg fun j _ => mul_nonneg (hv v hm j) (ha j i)
  exact (hp.good _ (by simpa using hvs : (vs.map (imageVec A)).length + 2 = d) en).transfer
    (imageVec A) (form_pull _ _)

theorem Lorentzian.specialize (hp : Lorentzian d p) (f : J → I) (w : Vec J)
    (hw : ∀ i, 0 ≤ w i) : Lorentzian d (pull (fun i => w i • point (f i)) p) := by
  apply hp.change
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul, point]
  split <;> simp [hw]

theorem quadratic_iff (p : Table I) (hn : NN p) :
    Lorentzian 2 p ↔ OnePos (hess p 0) := by
  constructor
  · exact fun h => h.test 0 (by simp)
  intro h
  apply lorentzian_iff.mpr
  refine ⟨hn,?_⟩
  intro vs hv _
  have e : vs = [] := List.length_eq_zero_iff.mp (by omega)
  subst vs
  exact h

end LorentzianMatroidExpansion
