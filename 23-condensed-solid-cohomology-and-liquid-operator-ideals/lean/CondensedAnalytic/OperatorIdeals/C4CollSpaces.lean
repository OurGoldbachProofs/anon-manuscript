import CondensedAnalytic.OperatorIdeals.C3Subspaces

/-! Nine-dimensional incidence estimates. Only the first and second vector
in an isotropic frame carry a quadratic constraint for this bound. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Further
open Module Finset CondensedAnalytic.OperatorIdeals.Geometry
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  [Fintype E] {B : LinearMap.BilinForm (ZMod p) E} {W : Submodule (ZMod p) E}

lemma all_bound (hp : 3 ≤ p) (hd : finrank (ZMod p) E = 9) (r : ℕ) (hr : r ≤ 7) :
    Nat.card {W : Submodule (ZMod p) E // finrank (ZMod p) W = r} ≤ 2*p^(r*(9-r)) := by
  let P (W : Submodule (ZMod p) E) := finrank (ZMod p) W = r
  have h : ∀ W, P W → finrank (ZMod p) W = r := fun _ h => h
  have hh := Nat.card_le_card_of_injective _ (record_inj h)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := E),Module.card_eq_pow_finrank (K := ZMod p),
    ZMod.card,hd] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) (r*r))
  refine (count_frames hp h).trans ((Nat.mul_le_mul_left 2 hh).trans_eq ?_)
  rw [mul_assoc,← pow_add,← pow_mul,← mul_add,Nat.sub_add_cancel (by omega : r ≤ 9),mul_comm r]

lemma totally_rank (hb : B.Nondegenerate) (hd : finrank (ZMod p) E = 9)
    (hw : Totally B W) : finrank (ZMod p) W ≤ 4 := by
  have h : W ≤ B.orthogonal W := by
    intro x hx
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy => hw y hy x hx
  have hh := Submodule.finrank_mono h
  rw [LinearMap.BilinForm.finrank_orthogonal hb,hd] at hh
  omega

lemma large_iso_count (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) {d : ℕ} (hl : 4 ≤ d)
    (hw : finrank (ZMod p) W = d+1) :
    (univ.filter (fun x : W => B x x = 0)).card ≤ 2 * p^d := by
  have hn : ¬ Totally B W := fun h => by have := totally_rank hb hd h; omega
  have h := iso_count hp hs hn
  rw [hw,pow_succ,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

variable [DecidableEq E]

lemma leaders_card (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) : (leaders B).card ≤ 2*p^8 := by
  have ht : finrank (ZMod p) (⊤ : Submodule (ZMod p) E) = 8+1 :=
    (finrank_top _ _).trans hd
  refine le_trans ?_ (large_iso_count hp hs hb hd (by decide) ht)
  apply card_le_card_of_injOn (fun x => (⟨x,Submodule.mem_top⟩ : (⊤ : Submodule (ZMod p) E)))
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
  exact fun _ _ _ _ he => congrArg Subtype.val he

lemma leader_fiber (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) (k : ℕ) {x : E} (hx : x ∈ leaders B) :
    (univ.filter fun a : Frames (k+2) (isotropicSpace B (k+2)) => record a 0 = x).card ≤
      2*p^7*(p^8)^k := by
  let W := B.orthogonal (Submodule.span (ZMod p) {x})
  have hw : finrank (ZMod p) W = 8 := by
    unfold W
    rw [LinearMap.BilinForm.finrank_orthogonal hb,hd,
      finrank_span_singleton (mem_filter.mp hx).2.1]
  let A := Frames (k+2) (isotropicSpace B (k+2))
  let T := {a : A // record a 0 = x}
  let Z := {y : W // B y y = 0}
  have hm (a : T) (i : Fin (k+2)) : record a.val i ∈ W := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine (congrArg (fun u => B (c • u) (record a.val i)) a.property.symm).trans ?_
    rw [map_smul,LinearMap.smul_apply]
    exact (congrArg (fun q => c • q)
      (a.val.1.property.2 _ (record_mem a.val 0) _ (record_mem a.val i))).trans (smul_zero _)
  let point (a : T) (i) : W := ⟨record a.val i,hm a i⟩
  let code (a : T) : Z × (Fin k → W) :=
    (⟨point a (Fin.succ 0),a.val.1.property.2 _ (record_mem a.val _) _ (record_mem a.val _)⟩,
      fun i => point a i.succ.succ)
  have hi : Function.Injective code := by
    intro a b he
    apply Subtype.ext
    apply record_inj (P := isotropicSpace B (k+2)) (fun _ h => h.1)
    funext i
    cases i using Fin.cases with
    | zero => exact a.property.trans b.property.symm
    | succ i =>
      cases i using Fin.cases with
      | zero => exact congrArg (fun u : Z × (Fin k → W) => u.1.val.val) he
      | succ i => exact congrArg (fun u : Z × (Fin k → W) => (u.2 i).val) he
  have h := Fintype.card_le_of_injective code hi
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Module.card_eq_pow_finrank (K := ZMod p) (V := W),ZMod.card,hw] at h
  unfold T Z at h
  rw [Fintype.card_subtype,Fintype.card_subtype] at h
  exact h.trans (Nat.mul_le_mul_right _ (large_iso_count hp hs hb hd (by decide : 4 ≤ 7) hw))

lemma iso_frames (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) (k : ℕ) :
    Nat.card (Frames (k+2) (isotropicSpace B (k+2))) ≤ 4*p^(8*k+15) := by
  let A := Frames (k+2) (isotropicSpace B (k+2))
  have hc (a : A) (_ : a ∈ univ) : record a 0 ∈ leaders B :=
    mem_filter.mpr ⟨mem_univ _,(record_indep a).ne_zero 0,
      a.1.property.2 _ (record_mem a 0) _ (record_mem a 0)⟩
  have h := card_le_mul_card_image_of_maps_to hc _ (fun _ h => leader_fiber hp hs hb hd k h)
  rw [card_univ] at h
  rw [Nat.card_eq_fintype_card]
  refine h.trans ((Nat.mul_le_mul_left _ (leaders_card hp hs hb hd)).trans_eq ?_)
  rw [pow_add,← pow_mul,show (15:ℕ) = 7+8 from rfl,pow_add]
  ring

theorem iso_bound (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 9) (r : ℕ) (hlo : 2 ≤ r) (hr : r ≤ 6) :
    Nat.card {W : Submodule (ZMod p) E // finrank (ZMod p) W = r ∧ Totally B W} ≤
      8*p^(8*r-1-r^2) := by
  have hv := iso_frames hp hs hb hd (r-2)
  rw [Nat.sub_add_cancel hlo,show 8*(r-2)+15 = 8*r-1 by omega] at hv
  have hf := count_frames (P := isotropicSpace B r) hp (r := r) (fun _ h => h.1)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) (r*r))
  refine hf.trans ((Nat.mul_le_mul_left _ hv).trans_eq ?_)
  have hq : r^2 ≤ 8*r-1 := by interval_cases r <;> decide
  rw [mul_assoc 8,← pow_add,← sq r,Nat.sub_add_cancel hq]
  ring

end CondensedAnalytic.OperatorIdeals.Further
