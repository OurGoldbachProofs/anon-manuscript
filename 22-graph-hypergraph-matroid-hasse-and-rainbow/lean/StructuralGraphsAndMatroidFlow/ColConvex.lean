module

public import StructuralGraphsAndMatroidFlow.ColPolygon

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Set
namespace Polygon
variable {V : Type*} [Finite V] {X Y : V → ℝ} {S : Set V}

lemma separator (L R : Set ℝ) (hL : L.Finite) (hR : R.Finite)
    (h : ∀ l ∈ L, ∀ r ∈ R, l < r) : ∃ t : ℝ, (∀ l ∈ L, l < t) ∧ ∀ r ∈ R, t < r := by
  by_cases a : L.Nonempty
  · obtain ⟨l,hl,ml⟩ := hL.exists_maximalFor id _ a
    have le (x) (hx : x ∈ L) : x ≤ l := le_of_not_gt fun e => e.not_ge (ml hx e.le)
    by_cases b : R.Nonempty
    · obtain ⟨r,hr,mr⟩ := hR.exists_minimalFor id _ b
      obtain ⟨t,ht,ht'⟩ := exists_between (h l hl r hr)
      exact ⟨t,fun x hx => (le _ hx).trans_lt ht,fun x hx =>
        ht'.trans_le (le_of_not_gt fun e => e.not_ge (mr hx e.le))⟩
    · exact ⟨l+1,fun x hx => (le _ hx).trans_lt (lt_add_one _),fun x hx => (b ⟨x,hx⟩).elim⟩
  · obtain ⟨l,hl⟩ := hR.bddBelow
    exact ⟨l-1,fun x hx => (a ⟨x,hx⟩).elim,fun _ hx => (sub_one_lt _).trans_le (hl hx)⟩

lemma supporting (h : Cup X Y S) (hi : Function.Injective X) (i : V) (hi' : i ∈ S) :
    ∃ t : ℝ, ∀ z ∈ S, z ≠ i → Y i - t * X i < Y z - t * X z := by
  let L := {z ∈ S | X z < X i}
  let R := {z ∈ S | X i < X z}
  obtain ⟨t,ht,hu⟩ := separator _ _ (L.toFinite.image (fun z => slope X Y z i))
    (R.toFinite.image (slope X Y i)) (by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact h a ha.1 i hi' b hb.1 ha.2 hb.2)
  refine ⟨t,?_⟩
  intro z hz ne
  rcases lt_or_gt_of_ne (hi.ne ne) with e | e
  · have a := (div_lt_iff₀ (sub_pos.mpr e)).mp (ht _ ⟨z,⟨hz,e⟩,rfl⟩)
    linarith
  · have a := (lt_div_iff₀ (sub_pos.mpr e)).mp (hu _ ⟨z,⟨hz,e⟩,rfl⟩)
    linarith

abbrev Plane := ℝ × ℝ

lemma cupConvex (p : V → Plane) (X Y : Plane → ℝ) (hx : IsLinearMap ℝ X)
    (hy : IsLinearMap ℝ Y) (hi : Function.Injective (X ∘ p))
    (h : Cup (X ∘ p) (Y ∘ p) S) :
    ConvexIndependent ℝ (fun z : S => p z) := by
  apply convexIndependent_iff_notMem_convexHull_sdiff.mpr
  intro i T hn
  obtain ⟨t,ht⟩ := supporting h hi i i.property
  let F := fun z => Y z - t * X z
  have linear : IsLinearMap ℝ F := by
    constructor
    · intro a b
      simp only [F,hx.map_add,hy.map_add]
      ring
    · intro a b
      simp only [F,hx.map_smul,hy.map_smul,smul_eq_mul]
      ring
  have sub : (fun z : S => p z) '' (T \ {i}) ⊆ {z | F (p i) < F z} := by
    rintro _ ⟨z,hz,rfl⟩
    exact ht _ z.property (fun e => hz.2 (Subtype.ext e))
  exact (lt_irrefl (F (p i))) (convexHull_min sub (convex_halfSpace_gt linear _) hn)

def GeneralPosition (p : V → Plane) : Prop :=
  Function.Injective p ∧ ∀ a b c, a ≠ b → b ≠ c → a ≠ c →
    ((p b).2 - (p a).2) * ((p c).1 - (p b).1) ≠
      ((p c).2 - (p b).2) * ((p b).1 - (p a).1)

lemma shear (p : V → Plane) (hp : Function.Injective p) :
    ∃ t : ℝ, Function.Injective (fun a => (p a).1 + t * (p a).2) := by
  let bad (z : V × V) := ((p z.2).1 - (p z.1).1) / ((p z.1).2 - (p z.2).2)
  obtain ⟨t,ht⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨t,?_⟩
  intro a b e
  dsimp at e
  by_cases h : (p a).2 = (p b).2
  · rw [h] at e
    exact hp (Prod.ext (add_right_cancel e) h)
  · exact (ht ⟨(a,b),(div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩).elim

theorem erdosSzekeres (p : V → Plane) (hp : GeneralPosition p) (k : ℕ)
    (hn : (2*k).choose k < Nat.card V) :
    ∃ S : Set V, S.ncard = k + 2 ∧ ConvexIndependent ℝ (fun z : S => p z) := by
  obtain ⟨t,ht⟩ := shear p hp.1
  let X := fun a : Plane => a.1 + t * a.2
  let Y := fun a : Plane => a.2
  have lx : IsLinearMap ℝ X := by
    constructor <;> intros <;> simp [X] <;> ring
  have ly : IsLinearMap ℝ Y := by
    constructor <;> intros <;> rfl
  have gp (a b c : V) (ab : X (p a) < X (p b)) (bc : X (p b) < X (p c)) :
      slope (X ∘ p) (Y ∘ p) a b ≠ slope (X ∘ p) (Y ∘ p) b c := by
    intro e
    have h := (div_eq_div_iff (sub_pos.mpr ab).ne' (sub_pos.mpr bc).ne').mp e
    apply hp.2 a b c (fun he => ab.ne (congrArg (X ∘ p) he)) (fun he => bc.ne (congrArg (X ∘ p) he))
      (fun he => (ab.trans bc).ne (congrArg (X ∘ p) he))
    dsimp [X,Y] at h
    linarith
  rcases cupsCaps (X ∘ p) (Y ∘ p) ht gp k k univ (by rw [ncard_univ, ← two_mul]; exact hn)
    with ⟨S,_,hs,h⟩ | ⟨S,_,hs,h⟩
  · exact ⟨S,hs,cupConvex p X Y lx ly ht h⟩
  · have lnx : IsLinearMap ℝ (-X) := by
      constructor <;> intros <;> simp [X] <;> ring
    have lny : IsLinearMap ℝ (-Y) := by
      constructor <;> intros <;> simp [Y,add_comm]
    exact ⟨S,hs,cupConvex p (-X) (-Y) lnx lny (fun i j e => ht (neg_injective e)) h⟩

theorem smallSets (p : V → Plane) (k : ℕ) (hk : k ≤ 1) (hn : k ≤ Nat.card V) :
    ∃ S : Set V, S.ncard = k ∧ ConvexIndependent ℝ (fun z : S => p z) := by
  obtain ⟨S,-,-,hS⟩ := exists_subset_ncard_eq (k := k) (s := (univ : Set V)) (by rw [ncard_univ]; exact hn)
  refine ⟨S,hS,convexIndependent_iff_notMem_convexHull_sdiff.mpr ?_⟩
  intro i T
  have h : T \ {i} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    exact hj.2 (Subtype.ext ((ncard_le_one S.toFinite).mp (hS.trans_le hk) _ j.property _ i.property))
  simp [h]
end Polygon

end StructuralGraphsAndMatroidFlow
