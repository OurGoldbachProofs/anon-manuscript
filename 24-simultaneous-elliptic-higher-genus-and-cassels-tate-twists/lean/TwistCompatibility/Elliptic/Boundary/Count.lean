import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

open LinearMap Module Submodule

abbrev F := ZMod 2
abbrev V := Fin 8 → F

/-- The eight coordinates read from low to high in the boundary code.
The dyadic coordinates are `a₁, a₁+b₁, c₁, a₂, a₂+b₂, c₂`. -/
def form : LinearMap.BilinForm F V :=
  LinearMap.mk₂ F
    (fun (x y : V) => x 0 * y 3 + x 3 * y 0 +
      (x 0 + x 1) * y 5 + (x 3 + x 4) * y 2 +
      x 5 * (y 0 + y 1) + x 2 * (y 3 + y 4) + x 6 * y 7 + x 7 * y 6)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem alternating : form.IsAlt := by
  intro x
  simp only [form, LinearMap.mk₂_apply]
  grind

theorem nonsingular : form.Nondegenerate := by
  have h (x : V) (hx : ∀ y, form x y = 0) : x = 0 := by
    have hz (i : Fin 8) := hx (Pi.single i 1)
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    have h4 := hz 4
    have h5 := hz 5
    have h6 := hz 6
    have h7 := hz 7
    simp [form] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i <;> simp <;> grind
  exact ⟨h, fun x hx => h x fun y => alternating.eq_iff.mpr (hx y)⟩

abbrev Isotropic (k : ℕ) :=
  {S : Submodule F V // finrank F S = k ∧ S ≤ form.orthogonal S}

abbrev Frame (k : ℕ) :=
  {a : Fin k → V // LinearIndependent F a ∧ ∀ i j, form (a i) (a j) = 0}

variable {k : ℕ}

def hull (a : Frame k) : Submodule F V := span F (Set.range a.val)

theorem dim_hull (a : Frame k) : finrank F (hull a) = k := by
  rw [hull, finrank_span_eq_card a.property.1, Fintype.card_fin]

theorem hull_orthogonal (a : Frame k) (x : V) (h : ∀ i, form (a.val i) x = 0) :
    x ∈ form.orthogonal (hull a) := by
  have hh : hull a ≤ LinearMap.ker (form x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact alternating.eq_iff.mp (h i)
  exact fun y hy => alternating.eq_iff.mp (hh hy)

theorem hull_iso (a : Frame k) : hull a ≤ form.orthogonal (hull a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hull_orthogonal a _ fun j => a.property.2 j i

abbrev Choices (a : Frame k) :=
  ((form.orthogonal (hull a) : Set V) \ (hull a : Set V) : Set V)

theorem choice_ext {a b : Σ v : Frame k, ↥(Choices v)}
    (h : a.1.val = b.1.val) (g : a.2.val = b.2.val) : a = b := by
  obtain ⟨a,v⟩ := a
  obtain ⟨b,w⟩ := b
  have hh : a = b := Subtype.ext h
  subst b
  have hw : v = w := Subtype.ext g
  rw [hw]

def extend (k : ℕ) : Frame (k+1) ≃ Σ a : Frame k, ↥(Choices a) where
  toFun a :=
    let b : Frame k := ⟨Fin.tail a.val, (linearIndependent_finSucc.mp a.property.1).1,
       fun i j => a.property.2 i.succ j.succ⟩
    ⟨b, a.val 0, And.intro (hull_orthogonal b (a.val 0) (fun i => a.property.2 i.succ 0))
       ((linearIndependent_finSucc (K := F) (v := a.val)).mp a.property.1).2⟩
  invFun a := ⟨Fin.cons a.2.val a.1.val,
    (by apply linearIndependent_finCons.mpr; exact ⟨a.1.property.1, a.2.property.2⟩), by
      intro i j
      have h u := a.2.property.1 (a.1.val u) (subset_span (Set.mem_range_self u))
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · exact alternating _
      · exact alternating.eq_iff.mp (h _)
      · exact h _
      · exact a.1.property.2 _ _⟩
  left_inv _ := by simp only [Fin.cons_self_tail, Subtype.coe_eta]
  right_inv a := by
    apply choice_ext
    · simp only [Fin.tail_cons]
    · simp only [Fin.cons_zero]

theorem choices_card (a : Frame k) : Nat.card ↥(Choices a) = 2^(8-k) - 2^k := by
  have hp (X : Submodule F V) : (X : Set V).ncard = 2 ^ finrank F X := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card X = _
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_coe_set_eq, Choices, Set.ncard_sdiff (show (hull a : Set V) ⊆
    (form.orthogonal (hull a) : Set V) from hull_iso a), hp, hp,
    LinearMap.BilinForm.finrank_orthogonal nonsingular, dim_hull, finrank_pi, Fintype.card_fin]

theorem step (k : ℕ) : Nat.card (Frame (k+1)) = Nat.card (Frame k) * (2^(8-k) - 2^k) := by
  let _ : Fintype (Frame k) := Fintype.ofFinite _
  rw [Nat.card_congr (extend k), Nat.card_sigma]
  simp only [choices_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem start : Nat.card (Frame 0) = 1 := by
  let _ : Nonempty (Frame 0) := ⟨⟨0,linearIndependent_empty_type, fun i => Fin.elim0 i⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩


abbrev Bases (s : Isotropic k) :=
  {v : Fin k → ↥s.val // LinearIndependent F v}

def forget (p : Σ s : Isotropic k, Bases s) : Frame k :=
  ⟨p.1.val.subtype ∘ p.2.val, p.2.property.map' _ (ker_subtype p.1.val),
   fun i j => p.1.property.2 (p.2.val j).property _ (p.2.val i).property⟩

theorem forget_hull (s : Isotropic k) (a : Bases s) : hull (forget ⟨s,a⟩) = s.val := by
  refine eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ((dim_hull _).trans s.property.1.symm)
  rintro _ ⟨i,rfl⟩
  exact (a.val i).property

theorem forget_bijective : Function.Bijective (forget (k := k)) := by
  constructor
  · rintro ⟨s,a⟩ ⟨t,b⟩ h
    have he : s = t := by
      apply Subtype.ext
      rw [← forget_hull s a, h, forget_hull]
    subst t
    have hv : a = b := by
      refine Subtype.ext (funext fun i => Subtype.ext ?_)
      exact congrArg (fun w : Frame k => w.val i) h
    rw [hv]
  · intro a
    let s : Isotropic k := ⟨hull a, dim_hull a, hull_iso a⟩
    let b : Fin k → ↥s.val := fun i => ⟨a.val i, subset_span (Set.mem_range_self i)⟩
    have hb : LinearIndependent F b := LinearIndependent.of_comp s.val.subtype a.property.1
    exact ⟨⟨s,b,hb⟩, rfl⟩

theorem frame_count (k : ℕ) [Fintype (Isotropic k)] :
    Nat.card (Frame k) = Fintype.card (Isotropic k) * ∏ i : Fin k, (2^k - 2^i.val) := by
  have hc (s : Isotropic k) : Nat.card (Bases s) = ∏ i : Fin k, (2^k - 2^i.val) := by
    rw [Bases, card_linearIndependent s.property.1.ge, s.property.1, ZMod.card]
  rw [← Nat.card_congr (Equiv.ofBijective forget forget_bijective), Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul]

instance (k : ℕ) : Fintype (Isotropic k) := Fintype.ofFinite _

theorem count_lagrangians : Fintype.card (Isotropic 4) = 2295 := by
  have h := frame_count 4
  rw [step 3,step 2,step 1,step 0,start,Fin.prod_univ_four] at h
  change 46267200 = Fintype.card (Isotropic 4) * 20160 at h
  omega

end TwistCompatibility.Elliptic.Boundary
