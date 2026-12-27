module
public import LorentzianMatroidExpansion.MasonNewton
public import LorentzianMatroidExpansion.Substitutions
public import LorentzianMatroidExpansion.WalkTensor

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] {p q : Table I} {d : ℕ}

theorem Lorentzian.layer (hp : Lorentzian d p) (hn : NN q)
    (h : ∀ s : Multiset I, s.card = d → p s = q s) : Lorentzian d q where
  nn := hn
  exch s t i hs ht h₁ h₂ he := by
    rw [← h _ (by simpa using hs)] at h₁
    rw [← h t ht] at h₂
    obtain ⟨j,hj,e⟩ := hp.exch s t i hs ht h₁ h₂ he
    exact ⟨j,hj,by rw [← h _ (by simpa using hs)]; exact e⟩
  test s hs := by
    have e : hess p s = hess q s := by
      funext i j
      exact h _ (by simpa using hs)
    rw [← e]
    exact hp.test s hs

theorem Lorentzian.rescale (hp : Lorentzian d p) {a : ℝ} (ha : 0 < a) :
    Lorentzian d (fun s => a * p s) where
  nn s := mul_nonneg ha.le (hp.nn _)
  exch s t i hs ht he hf hi := by
    obtain ⟨j,hj,e⟩ := hp.exch s t i hs ht (pos_of_mul_pos_right he ha.le)
      (pos_of_mul_pos_right hf ha.le) hi
    exact ⟨j,hj,mul_pos ha e⟩
  test s hs := (hp.test s hs).scale ha.le

theorem scale_point (a : ℝ) (i : I) (p : Table I) (s : Multiset I) :
    deriv (a • point i) p s = a * p (i ::ₘ s) := by
  simp [deriv,point,mul_ite,ite_mul]

theorem pull_coordinates (f : J → I) (w : Vec J) (p : Table I) (s : Multiset J) :
    pull (fun i => w i • point (f i)) p s =
    (s.map w).prod * p (s.map f) := by
  induction s using Multiset.induction_on generalizing p with
  | empty => simp [pull,mix_nil]
  | cons i s ih =>
    rw [pull_cons, ← mix_deriv]
    change pull (fun i => w i • point (f i)) (deriv (w i • point (f i)) p) s = _
    rw [ih,scale_point,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons]
    ring

theorem pad_slots (p : Table I) (i : I) (n : ℕ) (s : Multiset I) :
    along p (point i) n s = p (s + Multiset.replicate n i) := by
  induction n generalizing s with
  | zero => simp [along,mix_nil]
  | succ n ih =>
    rw [along,List.replicate_succ,mix_cons,deriv_point,slot,← along,ih]
    simp [Multiset.replicate_succ]

open scoped Classical in
def truncTable (M : Matroid I) : Table I := fun s =>
  if s.Nodup ∧ M.Indep (↑s.toFinset : Set I) then 1 else 0

theorem trunc_lorentzian (M : Matroid I) (r : ℕ) : Lorentzian r (truncTable M) := by
  classical
  let n := Fintype.card I
  have h : Lorentzian r (along (indepTable M) (point none) n) :=
    (indepTable_lorentzian_of_le M (d := r+n) (by omega)).along (by
      intro j; unfold point; split <;> norm_num)
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have u := (h.specialize some 1 (fun _ => zero_le_one)).rescale (inv_pos.mpr hn)
  have he : ∀ s : Multiset I, (s.map some + Multiset.replicate n none).filterMap id = s := by
    intro s
    generalize n = k
    induction k with
    | zero => simp [Multiset.filterMap_map]
    | succ k ih =>
      rw [Multiset.replicate_succ,Multiset.add_cons,Multiset.filterMap_cons_none none _ (f := id) rfl,ih]
  apply u.layer
  · intro s; unfold truncTable; split <;> norm_num
  intro s _
  rw [pull_coordinates,pad_slots]
  simp [truncTable,indepTable,Eligible,he,mul_ite,hn.ne']

open scoped Classical in
def bases (M : Matroid I) (w : Vec I) : Table I := fun s =>
  if s.Nodup ∧ M.IsBase (↑s.toFinset : Set I) then (s.map w).prod else 0

theorem basis_lorentzian (M : Matroid I) {r : ℕ} (hr : M.eRank = r)
    {w : Vec I} (hw : ∀ i, 0 ≤ w i) : Lorentzian r (bases M w) := by
  classical
  apply ((trunc_lorentzian M r).specialize id w hw).layer
  · intro s
    unfold bases
    split
    · exact Multiset.prod_nonneg (by
        intro a ha; obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha; exact hw i)
    exact le_rfl
  intro s hs
  have he : s.Nodup ∧ M.Indep (↑s.toFinset : Set I) ↔ s.Nodup ∧ M.IsBase (↑s.toFinset : Set I) := by
    refine ⟨fun ⟨hn,hi⟩ => ⟨hn,hi.isBase_of_eRk_ge (Set.toFinite _) ?_⟩, fun h => ⟨h.1,h.2.indep⟩⟩
    rw [hr, hi.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,
      Multiset.toFinset_card_of_nodup hn,hs]
  rw [pull_coordinates]
  simp [bases,truncTable,he,mul_ite]

open Walk

theorem basis_mass (M : Matroid I) {r : ℕ} (hr : M.eRank = r)
    {w : Vec I} (hw : ∀ i, 0 < w i) : 0 < completeMass (bases M w) r 0 := by
  classical
  apply nonempty_mass (basis_lorentzian M hr (fun i => (hw i).le)).nn
  obtain ⟨B,hB⟩ := M.exists_isBase
  let t := B.toFinset
  have ht : (↑t : Set I) = B := by simp [t]
  have hc : (t.card : ℕ∞) = r := by
    rw [← Set.encard_coe_eq_coe_finsetCard,ht,hB.encard_eq_eRank,hr]
  have hprod : 0 < ∏ i ∈ t, w i := prod_pos (fun i _ => hw i)
  refine ⟨t.val,by exact_mod_cast hc,?_⟩
  rw [bases,ite_eq_left]
  · exact hprod
  exact ⟨t.nodup, by rw [Finset.val_toFinset,ht]; exact hB⟩

def basisLaw (M : Matroid I) {r : ℕ} (hr : M.eRank = r)
    {w : Vec I} (hw : ∀ i, 0 < w i) : Law I r :=
  tensorLaw (basis_lorentzian M hr fun i => (hw i).le).nn (basis_mass M hr hw)

theorem matroid_gap (M : Matroid I) {n : ℕ} (hr : M.eRank = ((n+1 : ℕ) : ℕ∞))
    {w : Vec I} (hw : ∀ i, 0 < w i) {f : List I → ℝ} (hf : Walk.Symmetric f) :
    let W := basisLaw M hr hw
    W.dot (n+1) f (W.heat f) ≤
      (1 - 1/((n : ℝ)+1)) * W.normSq (n+1) f + W.mean (n+1) f ^ 2 / ((n:ℝ)+1) :=
  tensor_alov (basis_lorentzian M hr fun i => (hw i).le) (basis_mass M hr hw) rfl hf

theorem matroid_mixing (M : Matroid I) {n : ℕ} (hr : M.eRank = ((n+1 : ℕ) : ℕ∞))
    {w : Vec I} (hw : ∀ i, 0 < w i) {f : List I → ℝ} (hf : Walk.Symmetric f)
    (hz : (basisLaw M hr hw).mean (n+1) f = 0) (t : ℕ) :
    let W := basisLaw M hr hw
    W.normSq (n+1) (W.evolve f t) ≤
      (1 - 1/((n : ℝ)+1))^(2*t) * W.normSq (n+1) f := by
  have hp := basis_lorentzian M hr fun i => (hw i).le
  have hm := basis_mass M hr hw
  exact (basisLaw M hr hw).mixing (by omega) (tensor_connected hp hm)
    (tensor_hessian hp hm) hf hz t

end LorentzianMatroidExpansion
