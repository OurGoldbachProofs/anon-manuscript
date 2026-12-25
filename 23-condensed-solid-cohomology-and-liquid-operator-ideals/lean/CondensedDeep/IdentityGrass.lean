import CondensedDeep.IdentityRank
import CondensedDeep.IdentityDescent

/-! Ordered frames count all lower intervals of the subspace lattice. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
namespace CondensedDeep.Grass
open Module Finset Submodule Newton
open CondensedAnalytic.OperatorIdeals.Geometry
open scoped Classical

abbrev Spaces (q : ℕ) [Fact q.Prime] (V : Type) [AddCommGroup V] [Module (ZMod q) V]
    (l : ℕ) := {U : Submodule (ZMod q) V // finrank (ZMod q) U = l}

variable {q k l t n : ℕ} 

def framePrice (q n k : ℕ) : ℝ := ∏ i ∈ range k, ((q:ℝ)^n-(q:ℝ)^i)

lemma framePrice_pos (hq : 3 ≤ q) (hk : k ≤ n) : 0 < framePrice q n k := by
  have hp : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  exact prod_pos fun i hi => sub_pos.mpr (pow_lt_pow_right₀ hp ((mem_range.mp hi).trans_le hk))

lemma framePrice_flag (hq : 3 ≤ q) (n k t : ℕ) :
    flag q n k t = framePrice q t k / framePrice q n k := by
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  rw [flag_formula hp,prod_div_distrib]
  rfl

variable [Fact q.Prime] {V : Type} [AddCommGroup V] [Module (ZMod q) V]

def test {ι : Type} (A : ι → ι → Module.End (ZMod q) V) (l : ℕ)
    (U : Spaces q V l) (i j : ι) :=
  finrank (ZMod q) (U.val.mkQ.comp ((A i j).domRestrict U.val)).ker

variable [Fintype V]

lemma framePrice_card (hV : finrank (ZMod q) V = n) (k : ℕ) :
    (Nat.card {v : Fin k → V // LinearIndependent (ZMod q) v} : ℝ) = framePrice q n k := by
  by_cases h : k ≤ n
  · rw [card_linearIndependent (h.trans_eq hV.symm),ZMod.card,hV,
      Fin.prod_univ_eq_prod_range (fun i => q^n-q^i),Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    have hq := (Fact.out : q.Prime).pos
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq ((mem_range.mp hi).le.trans h)),
      Nat.cast_pow,Nat.cast_pow]
  have z : IsEmpty {v : Fin k → V // LinearIndependent (ZMod q) v} := by
    constructor
    intro v
    have := v.property.fintype_card_le_finrank
    rw [Fintype.card_fin,hV] at this
    exact h this
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff.mpr z,Nat.cast_zero,framePrice]
  exact (prod_eq_zero (mem_range.mpr (lt_of_not_ge h)) (sub_self _)).symm

def lowerSpaces (D : Submodule (ZMod q) V) (k : ℕ) : Finset (Spaces q V k) :=
  univ.filter fun W => W.val ≤ D

lemma lower_frames (D : Submodule (ZMod q) V) (k : ℕ) :
    Nat.card {v : Fin k → D // LinearIndependent (ZMod q) v} =
    (lowerSpaces D k).card * Nat.card {v : Fin k → (Fin k → ZMod q) //
      LinearIndependent (ZMod q) v} := by
  let S := {W : Spaces q V k // W.val ≤ D}
  let T (W : S) := {v : Fin k → W.val.val // LinearIndependent (ZMod q) v}
  let E := {v : Fin k → D // LinearIndependent (ZMod q) v}
  let lift (x : Σ W : S, T W) : Fin k → D :=
    fun i => ⟨(x.2.val i).val,x.1.property (x.2.val i).property⟩
  let f (x : Σ W : S, T W) : E :=
    ⟨lift x,LinearIndependent.of_comp D.subtype
      (x.2.property.map' x.1.val.val.subtype x.1.val.val.ker_subtype)⟩
  have inj : Function.Injective f := by
    intro x y e
    let g (a : Σ W : S, T W) : Frames k (fun W : Submodule (ZMod q) V =>
        finrank (ZMod q) W = k) := ⟨a.1.val,a.2⟩
    have hh : record (g x) = record (g y) :=
      congrArg (fun a : E => D.subtype ∘ a.val) e
    have eq : g x = g y := record_inj (P := fun W => finrank (ZMod q) W = k)
      (fun _ h => h) hh
    rcases x with ⟨X,v⟩
    rcases y with ⟨Y,w⟩
    have h : X = Y := Subtype.ext (congrArg Sigma.fst eq)
    subst Y
    exact congrArg (Sigma.mk X) (eq_of_heq (Sigma.mk.inj eq).2)
  have surj : Function.Surjective f := by
    intro v
    let u := D.subtype ∘ v.val
    have hu : LinearIndependent (ZMod q) u := v.property.map' D.subtype D.ker_subtype
    let W := Submodule.span (ZMod q) (Set.range u)
    have hw : W ≤ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (v.val i).property
    let z : Fin k → W := fun i => ⟨u i,subset_span (Set.mem_range_self i)⟩
    have hz : LinearIndependent (ZMod q) z := LinearIndependent.of_comp W.subtype hu
    exact ⟨⟨⟨⟨W,(finrank_span_eq_card hu).trans (Fintype.card_fin _)⟩,hw⟩,z,hz⟩,
      Subtype.ext (funext fun i => Subtype.ext rfl)⟩
  have ht (W : S) : Nat.card (T W) = Nat.card {v : Fin k → (Fin k → ZMod q) //
      LinearIndependent (ZMod q) v} := by
    have hd : finrank (ZMod q) (Fin k → ZMod q) = k := by simp
    unfold T
    rw [card_linearIndependent W.val.property.ge,card_linearIndependent hd.ge,W.val.property,hd]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),Nat.card_sigma]
  simp only [ht,sum_const,card_univ,smul_eq_mul]
  rw [show Fintype.card S = (lowerSpaces D k).card from Fintype.card_subtype _]

lemma lower_card (D : Submodule (ZMod q) V) (hD : finrank (ZMod q) D = t) (k : ℕ) :
    ((lowerSpaces D k).card : ℝ) * framePrice q k k = framePrice q t k := by
  have hd : finrank (ZMod q) (Fin k → ZMod q) = k := by simp
  rw [← framePrice_card hD,lower_frames,Nat.cast_mul,framePrice_card hd]

lemma spaces_card (hV : finrank (ZMod q) V = n) (k : ℕ) :
    (Fintype.card (Spaces q V k) : ℝ) * framePrice q k k = framePrice q n k := by
  simpa only [lowerSpaces,le_top,filter_true,card_univ] using
    lower_card (⊤ : Submodule (ZMod q) V) ((finrank_top _ _).trans hV) k

lemma spaces_pos (hq : 3 ≤ q) (hV : finrank (ZMod q) V = n) (hk : k ≤ n) :
    0 < (Fintype.card (Spaces q V k) : ℝ) := by
  have hv := framePrice_pos hq hk
  rw [← spaces_card hV k] at hv
  exact pos_of_mul_pos_left hv (framePrice_pos hq le_rfl).le

lemma lower_sum (hq : 3 ≤ q) (D : Submodule (ZMod q) V) (hD : finrank (ZMod q) D = t)
    (hV : finrank (ZMod q) V = n) (hk : k ≤ n) :
    (∑ W : Spaces q V k, if W.val ≤ D then (1:ℝ) else 0) =
      Fintype.card (Spaces q V k) * flag q n k t := by
  rw [sum_boole,framePrice_flag hq,← mul_div_assoc,
    eq_div_iff (framePrice_pos hq hk).ne',← spaces_card hV k,
    ← lower_card D hD k]
  unfold lowerSpaces
  ring

end CondensedDeep.Grass
