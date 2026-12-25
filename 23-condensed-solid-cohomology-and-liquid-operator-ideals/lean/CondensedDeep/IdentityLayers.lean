import CondensedDeep.IdentityElimination
import CondensedDeep.IdentityPullback
import CondensedDeep.IdentitySparse
import CondensedDeep.IdentityRank

/-! Real rank-one decompositions on each finite-field rank stratum.
The map assigning keys need not be surjective or even linear. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
open Finset Module
open CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Layers
open Newton
open scoped Classical

def size (q : ℝ) (l m t : ℕ) :=
  node q l t ^ m * ∏ i ∈ Ico m l, node q l (i+1)

def saving (l c t : ℕ) := t*(c-l+t)
def colors (q l c t : ℕ) := q^((l-t)*(c+t))

def fee (q l c m t L : ℕ) (a : ℝ) :=
  (2*(colors q l c t:ℝ))^2 * (((L:ℝ)+1)*size q l m t) * a

variable {q l c m t L : ℕ}

lemma saving_card (q : ℕ) (hc : l ≤ c) (ht : t ≤ l) :
    colors q l c t * q^(saving l c t) = q^(l*c) := by
  rw [colors,saving,← pow_add]
  congr 1
  have h₁ := Nat.sub_add_cancel ht
  have h₂ := Nat.sub_add_cancel hc
  nlinarith only [congrArg (fun n => n*t) h₁,congrArg (fun n => n*c) h₁,
      congrArg (fun n => t*n) h₂]

lemma size_pos {q : ℝ} (hq : 2 ≤ q) (l m t : ℕ) : 0 < size q l m t :=
  mul_pos (pow_pos (node_pos hq _ _) _) (prod_pos fun _ _ => node_pos hq _ _)

variable [Fact q.Prime] {U V : Type} [AddCommGroup U] [AddCommGroup V]
  [Module (ZMod q) U] [Module (ZMod q) V] [Fintype U] [Fintype V]
  {ι : Type} [Fintype ι]

lemma tail (hq : 3 ≤ q) (hU : finrank (ZMod q) U = l)
    (hV : finrank (ZMod q) V = c) (hc : l ≤ c) (ht : t ≤ l)
    (y : U →ₗ[ZMod q] V) :
    Nat.card {x : U →ₗ[ZMod q] V // t ≤ finrank (ZMod q) (x-y).ker} ≤
      64*colors q l c t := by
  have he := Nat.card_congr (Equiv.subtypeEquiv
    (p := fun x : U →ₗ[ZMod q] V => t ≤ finrank (ZMod q) (x-y).ker)
    (q := fun x : U →ₗ[ZMod q] V => t ≤ finrank (ZMod q) x.ker)
    (Equiv.subRight y) (fun _ => Iff.rfl))
  rw [he]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < q by omega) (saving l c t))
  rw [mul_assoc 64,saving_card _ hc ht]
  exact (Grass.rank_deficiency_count hq hU hV hc ht).trans
    (Nat.mul_le_mul_right _ (by decide))

theorem stratum (hq : 3 ≤ q) (hU : finrank (ZMod q) U = l)
    (hV : finrank (ZMod q) V = c) (hc : l ≤ c) (hm : m ≤ l) (ht : t ≤ m)
    (hL : (q^(l*c))^2 * 3^64 < 2^L)
    (g : ι → U →ₗ[ZMod q] V) {D : Type} [Fintype D] [DecidableEq D] {a : ℝ}
    (hd : q^(saving l c t) ≤ Fintype.card D) (ha : 0 ≤ a)
    (hid : HalfCost (eye (ι := D)) a) :
    HalfCost (fun i j => if finrank (ZMod q) (g i-g j).ker = t
        then profile q l m t else 0)
      (((Fintype.card ι:ℝ)/(q:ℝ)^(l*c)) * fee q l c m t L a) := by
  let K := U →ₗ[ZMod q] V
  let _ : Finite K := Grass.hom_finite (q := q) U V
  let _ : Fintype K := Fintype.ofFinite K
  have hk : Fintype.card K = q^(l*c) := by
    unfold K
    rw [Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,Module.finrank_linearMap,hU,hV]
  have hp : 0 < q := by omega
  have hp' : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  let S (y : K) := univ.filter fun x : K => t ≤ finrank (ZMod q) (x-y).ker
  let E (x : K) := if finrank (ZMod q) x.ker = t then profile q l m t else 0
  have hc' : ∀ y, (S y).card ≤ 64 * colors q l c t := by
    intro y
    have h := tail hq hU hV hc (ht.trans hm) y
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    exact h
  have hl : Fintype.card K ^ 2 * 3^64 < 2^L := hk.symm ▸ hL
  have h₁ : Fintype.card K ≤ colors q l c t * Fintype.card D := by
    rw [hk,← saving_card q hc (ht.trans hm)]
    exact Nat.mul_le_mul_left _ hd
  have h₂ (x y : K) : |E (x-y)| ≤ size q l m t := by
    unfold E
    split
    · exact profile_bound hp' hm ht
    rw [abs_zero]
    exact (size_pos hp' _ _ _).le
  have h₃ (x y : K) (h : x ∉ S y) : E (x-y) = 0 := by
    have hz : finrank (ZMod q) (x-y).ker ≠ t :=
      fun e => h (mem_filter.mpr ⟨mem_univ _,e.ge⟩)
    simp only [E,ite_eq_right hz]
  have h₄ := Sparse.sparse_cost (show 0 < colors q l c t from pow_pos hp _) hl S hc'
    ((pow_pos hp _).trans_le hd) h₁ (fun x y => E (x-y)) (size_pos hp' l m t).le h₂ h₃ ha hid
  have hh := Pullback.translate g E h₄
  rw [hk,Nat.cast_pow] at hh
  exact hh

theorem full_profile (hq : 3 ≤ q) (hU : finrank (ZMod q) U = l)
    (hV : finrank (ZMod q) V = c) (hc : l ≤ c) (hm : m ≤ l)
    (hL : (q^(l*c))^2 * 3^64 < 2^L)
    (g : ι → U →ₗ[ZMod q] V) {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ t ≤ m, ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (a : ℝ),
      q^(saving l c t) ≤ Fintype.card D ∧ 0 ≤ a ∧ HalfCost (eye (ι := D)) a ∧
        fee q l c m t L a ≤ B) :
    HalfCost (fun i j => profile q l m (finrank (ZMod q) (g i-g j).ker))
      (((m:ℝ)+1)^2 * (((Fintype.card ι:ℝ)/(q:ℝ)^(l*c)) * B)) := by
  let M (t : Fin (m+1)) (i j : ι) :=
    if finrank (ZMod q) (g i-g j).ker = t.val then profile q l m t.val else 0
  have h (t : Fin (m+1)) : HalfCost (M t) (((Fintype.card ι:ℝ)/(q:ℝ)^(l*c)) * B) := by
    have ht := Nat.le_of_lt_succ t.isLt
    obtain ⟨D,ft,de,a,hd,ha,he,hu⟩ := hi t.val ht
    exact (stratum hq hU hV hc hm ht hL g hd ha he).mono
      (mul_le_mul_of_nonneg_left hu (by positivity))
  have hh := HalfCost.sum (by positivity) h
  have eq : (fun i j => ∑ t, M t i j) =
      (fun i j => profile q l m (finrank (ZMod q) (g i-g j).ker)) := by
    funext i j
    let z := finrank (ZMod q) (g i-g j).ker
    change (∑ t : Fin (m+1), if z = t.val then profile q l m t.val else 0) = profile q l m z
    rw [← Finset.sum_range (n := m+1) (fun t => if z = t then profile q l m t else 0),
      sum_ite_eq]
    simp only [mem_range]
    split
    · rfl
    exact (profile_zero q (by omega)
      (((g i-g j).ker.finrank_le).trans hU.le)).symm
  rw [eq,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hh
  exact hh

end CondensedDeep.Layers
