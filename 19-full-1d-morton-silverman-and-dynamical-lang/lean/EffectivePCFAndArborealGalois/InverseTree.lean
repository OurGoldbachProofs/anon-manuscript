import Mathlib
import EffectivePCFAndArborealGalois.LayerGrowth
import EffectivePCFAndArborealGalois.SquareClassCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.InverseTree

export EffectivePCFAndArborealGalois.BinaryPortraits (W Fork wreath mul_flip mul_part faithful move)
export EffectivePCFAndArborealGalois.PreimageAction (Ω Γ quad label action portrait regular)
export EffectivePCFAndArborealGalois.SquareClassCriterion (Full adjusted)

def mapFork {A B : Type} [Group A] [Group B] (f : A →* B) : Fork A →* Fork B where
  toFun w := ⟨w.flip, fun i => f (w.part i)⟩
  map_one' := by
    refine EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext rfl ?_
    exact funext fun _ => f.map_one
  map_mul' u v := by
    refine EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext rfl ?_
    exact funext fun _ => f.map_mul _ _

def truncate : (n : ℕ) → W (n+1) →* W n
  | 0 => 1
  | n+1 => (wreath n).symm.toMonoidHom.comp
    ((mapFork (truncate n)).comp (wreath (n+1)).toMonoidHom)

def tree : Subgroup (∀ n, W n) where
  carrier := {w | ∀ n, truncate n (w (n+1)) = w n}
  one_mem' n := (truncate n).map_one
  mul_mem' hx hy n := ((truncate n).map_mul _ _).trans (congrArg₂ (· * ·) (hx n) (hy n))
  inv_mem' hx n := (map_inv (truncate n) _).trans (congrArg Inv.inv (hx n))

theorem restrict_portrait (m k : ℚ) (n : ℕ) (g : Γ) (x : Ω) :
    truncate n (portrait m k (n+1) g x) = portrait m k n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    apply (wreath n).injective
    refine EffectivePCFAndArborealGalois.BinaryPortraits.Fork.ext rfl ?_
    exact funext fun i => ih (PreimageAction.child m k x i)

noncomputable def representation (m k a : ℚ) : Γ →* tree where
  toFun g := ⟨fun n => action m k a n g, fun n => restrict_portrait m k n g a⟩
  map_one' := Subtype.ext (funext fun n => (action m k a n).map_one)
  map_mul' g h := Subtype.ext (funext fun n => (action m k a n).map_mul g h)

def Regular (m k a : ℚ) : Prop := ∀ j : ℕ, (quad (m:Ω) k)^[j] k ≠ (a:Ω)

theorem regular_of_full {m k a : ℚ} (h : Full m k a) : Regular m k a := by
  intro j
  have eq : (quad (m:Ω) k)^[j] k = ((quad m k)^[j] k : ℚ) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [quad]
  rw [eq]
  apply Rat.cast_injective.ne
  have hn := (h (j+1)).1 j (Nat.lt_succ_self j)
  intro he
  apply hn
  cases j with
  | zero => rw [adjusted, show a = k from he.symm, sub_self]
  | succ j => rw [adjusted, he, sub_self]

theorem equation_closed (x : Ω) (h : Γ) : IsClosed {g : Γ | g x = h x} := by
  have e : {g : Γ | g x = h x} =
      (fun g : Γ => h.symm * g) ⁻¹' (MulAction.stabilizer Γ x : Set Γ) := by
    ext g
    change g x = h x ↔ h.symm (g x) = x
    exact (h.symm_apply_eq).symm
  rw [e]
  exact ((MulAction.stabilizer Γ x).isClosed_of_isOpen
    (stabilizer_isOpen_of_isIntegral x)).preimage (continuous_const.mul continuous_id)

variable {m k a : ℚ}

theorem closed_fiber (reg : Regular m k a) (n : ℕ) (h : Γ) :
    IsClosed {g : Γ | action m k a n g = action m k a n h} := by
  have eq : {g : Γ | action m k a n g = action m k a n h} =
      ⋂ v, {g : Γ | g (label m k n a v) = h (label m k n a v)} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, LayerGrowth.leaf_value]
    exact ⟨fun e _ => by rw [e], fun he => faithful _ _ _ (fun v =>
      regular m k n a (fun j _ => reg j) (he v))⟩
  rw [eq]
  exact isClosed_iInter fun _ => equation_closed _ _

theorem descend (w : tree) {i j : ℕ} (hij : i ≤ j) {g : Γ}
    (he : action m k a j g = w.val j) : action m k a i g = w.val i := by
  induction j, hij using Nat.le_induction with
  | base => exact he
  | succ j _ ih =>
    apply ih
    rw [← w.property j, ← he]
    exact (restrict_portrait m k j g a).symm

theorem lift_all (reg : Regular m k a) (w : tree)
    (h : ∀ n, w.val n ∈ (action m k a n).range) :
    w ∈ (representation m k a).range := by
  let T (n : ℕ) := {g : Γ | action m k a n g = w.val n}
  have hc (n : ℕ) : IsClosed (T n) := by
    obtain ⟨g,hg⟩ := h n
    unfold T
    rw [← hg]
    exact closed_fiber reg n g
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun i _ he => descend w (Nat.le_succ i) he) h (hc 0).isCompact hc
  exact ⟨g, Subtype.ext (funext fun n => Set.mem_iInter.mp hg n)⟩

theorem surjectivity (h : Full m k a) : Function.Surjective (representation m k a) :=
  fun w => lift_all (regular_of_full h) w (fun n => (h n).2 (w.val n))

theorem no_large_embedding (reg : Regular m k a) {I : ℕ}
    (h : ∀ n, (action m k a n).range.index ≤ I)
    (q : Fin (I+1) → tree ⧸ (representation m k a).range) : ¬Function.Injective q := by
  intro inj
  let f (i : Fin (I+1)) : tree := (q i).out
  let u (n : ℕ) (i : Fin (I+1)) : W n ⧸ (action m k a n).range :=
    QuotientGroup.mk ((f i).val n)
  have collision (n : ℕ) : ∃ p : Fin (I+1) × Fin (I+1), p.1 ≠ p.2 ∧ u n p.1 = u n p.2 := by
    by_contra! hh
    have hi : Function.Injective (u n) := fun x y e =>
      Classical.byContradiction (fun ne => hh (x,y) ne e)
    have hx := Nat.card_le_card_of_injective (u n) hi
    rw [Nat.card_fin, ← Subgroup.index_eq_card] at hx
    exact (Nat.not_succ_le_self I) (hx.trans (h n))
  choose p hp using collision
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber p
  have hu : (p ⁻¹' {b}).Infinite := Set.infinite_coe_iff.mp hb
  have he : (f b.1)⁻¹ * f b.2 ∈ (representation m k a).range := by
    apply lift_all reg
    intro i
    obtain ⟨j,hj,hij⟩ := hu.exists_gt i
    have hh := (hp j).2
    rw [show p j = b from hj] at hh
    obtain ⟨g,hg⟩ := QuotientGroup.eq.mp hh
    exact ⟨g,descend ((f b.1)⁻¹ * f b.2) hij.le hg⟩
  have hq := QuotientGroup.eq.mpr he
  unfold f at hq
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq
  obtain ⟨j,hj⟩ := hu.nonempty
  have hn := (hp j).1
  rw [show p j = b from hj] at hn
  exact hn (inj hq)

theorem finite_index (reg : Regular m k a) {I : ℕ} (h : ∀ n, (action m k a n).range.index ≤ I) :
    Finite (tree ⧸ (representation m k a).range) ∧ (representation m k a).range.index ≤ I := by
  let Q := tree ⧸ (representation m k a).range
  have hf : Finite Q := by
    by_contra! hi
    have : Infinite Q := hi
    let e := Infinite.natEmbedding Q
    exact no_large_embedding reg h (fun i => e i.val) (e.injective.comp Fin.val_injective)
  refine ⟨hf, ?_⟩
  rw [Subgroup.index_eq_card]
  let : Fintype Q := Fintype.ofFinite _
  change Nat.card Q ≤ I
  by_contra! he
  rw [Nat.card_eq_fintype_card] at he
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (I+1)) ≤ Fintype.card Q by simpa)
  exact no_large_embedding reg h e e.injective

end EffectivePCFAndArborealGalois.InverseTree

#print axioms EffectivePCFAndArborealGalois.InverseTree.restrict_portrait
#print axioms EffectivePCFAndArborealGalois.InverseTree.regular_of_full
#print axioms EffectivePCFAndArborealGalois.InverseTree.equation_closed
#print axioms EffectivePCFAndArborealGalois.InverseTree.closed_fiber
#print axioms EffectivePCFAndArborealGalois.InverseTree.descend
#print axioms EffectivePCFAndArborealGalois.InverseTree.lift_all
#print axioms EffectivePCFAndArborealGalois.InverseTree.surjectivity
#print axioms EffectivePCFAndArborealGalois.InverseTree.no_large_embedding
#print axioms EffectivePCFAndArborealGalois.InverseTree.finite_index
