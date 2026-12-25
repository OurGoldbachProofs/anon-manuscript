import CondensedAnalytic.OperatorIdeals.C3IsoCount

/-! Counting subspaces by injectively recording ordered independent frames. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Geometry
open Module Finset
open scoped Classical
variable {p r : ℕ}

lemma product_gap {ι : Type} (s : Finset ι) (M : ℕ) (a : ι → ℕ) :
    M * M^s.card ≤ M*(∏ i ∈ s, (M-a i)) + M^s.card * ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : (∏ j ∈ s, (M-a j)) ≤ M^s.card := by
      simpa only [prod_const] using prod_le_prod (s := s) (fun j _ => Nat.sub_le M (a j))
    have hh := Nat.mul_le_mul_left (M*a i) h
    have he := Nat.mul_le_mul_left (M*(∏ j ∈ s, (M-a j))) (by omega : M ≤ M-a i + a i)
    rw [card_insert_of_notMem hi,prod_insert hi,sum_insert hi,pow_succ]
    linarith only [hh,he,Nat.mul_le_mul_left M ih]

lemma frames_lower (hp : 3 ≤ p) (r : ℕ) :
    p^(r*r) ≤ 2 * ∏ i : Fin r, (p^r - p^i.val) := by
  have hg : 2 * (∑ i : Fin r, p^i.val) ≤ p^r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => p^i)]
    have h := geom_sum_mul_add (p-1) r
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    linarith only [h, Nat.mul_le_mul_left (∑ i ∈ range r, p^i) (by omega : 2 ≤ p-1)]
  have hh := product_gap univ (p^r) (fun i : Fin r => p^i.val)
  rw [card_univ,Fintype.card_fin] at hh
  rw [pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < p) r)
  linarith only [hh,Nat.mul_le_mul_left ((p^r)^r) hg]

variable [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]

abbrev Frames (r : ℕ) (P : Submodule (ZMod p) E → Prop) :=
  Σ W : {W : Submodule (ZMod p) E // P W},
    {f : Fin r → W.val // LinearIndependent (ZMod p) f}

variable {P : Submodule (ZMod p) E → Prop}

def record (x : Frames r P) (i : Fin r) : E := (x.2.val i).val

lemma record_mem (x : Frames r P) (i : Fin r) : record x i ∈ x.1.val := (x.2.val i).property

lemma record_indep (x : Frames r P) : LinearIndependent (ZMod p) (record x) :=
  x.2.property.map' x.1.val.subtype x.1.val.ker_subtype

variable [Fintype E]

lemma record_span (h : ∀ W, P W → finrank (ZMod p) W = r) (x : Frames r P) :
    Submodule.span (ZMod p) (Set.range (record x)) = x.1.val := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact record_mem x i
  rw [finrank_span_eq_card (record_indep x),Fintype.card_fin,h _ x.1.property]

lemma record_inj (h : ∀ W, P W → finrank (ZMod p) W = r) :
    Function.Injective (record (r := r) (P := P)) := by
  rintro ⟨W,f⟩ ⟨V,g⟩ he
  have hw : W = V := by
    apply Subtype.ext
    exact (record_span h ⟨W,f⟩).symm.trans
      ((congrArg (fun t => Submodule.span (ZMod p) (Set.range t)) he).trans (record_span h ⟨V,g⟩))
  subst V
  congr 1
  exact Subtype.ext (funext fun i => Subtype.ext (congrFun he i))

lemma count_frames (hp : 3 ≤ p) (h : ∀ W, P W → finrank (ZMod p) W = r) :
    Nat.card {W // P W} * p^(r*r) ≤ 2 * Nat.card (Frames r P) := by
  have hb (W : {W // P W}) : p^(r*r) ≤
      2 * Nat.card {f : Fin r → W.val // LinearIndependent (ZMod p) f} := by
    have he := h _ W.property
    rw [card_linearIndependent he.ge,ZMod.card,he]
    exact frames_lower hp r
  rw [Frames,Nat.card_sigma,mul_sum,Nat.card_eq_fintype_card]
  simpa only [sum_const,card_univ,smul_eq_mul] using (sum_le_sum (s := univ) fun W _ => hb W)

lemma all_bound (hp : 3 ≤ p) (hd : finrank (ZMod p) E = 7) (r : ℕ) (hr : r ≤ 6) :
    Nat.card {W : Submodule (ZMod p) E // finrank (ZMod p) W = r} ≤ 2*p^(r*(7-r)) := by
  let P (W : Submodule (ZMod p) E) := finrank (ZMod p) W = r
  have h : ∀ W, P W → finrank (ZMod p) W = r := fun _ h => h
  have hh := Nat.card_le_card_of_injective _ (record_inj h)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := E),Module.card_eq_pow_finrank (K := ZMod p),
    ZMod.card,hd] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) (r*r))
  refine (count_frames hp h).trans ((Nat.mul_le_mul_left 2 hh).trans_eq ?_)
  rw [mul_assoc,← pow_add,← pow_mul,← mul_add,Nat.sub_add_cancel (by omega : r ≤ 7),mul_comm r]

end CondensedAnalytic.OperatorIdeals.Geometry
