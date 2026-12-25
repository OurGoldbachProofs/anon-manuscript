import CondensedDeepExt.HomInteger

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {w : ℕ → ℕ}

/-- Finite truncations of the formal inverse of the telescope difference. -/
def solveTo {A : Type*} [AddCommGroup A] (x : ℕ → A) : ℕ → ℕ → A
  | 0, _ => 0
  | n+1, j => x j + factorialBase j • solveTo x n (j+1)

lemma solve_stable {A : Type*} [AddCommGroup A] (x : ℕ → A) (j k : ℕ)
    (hk : ∀ a : A, factorialBase (j+k) • a = 0) (n m : ℕ) (hn : k < n) (hm : k < m) :
    solveTo x n j = solveTo x m j := by
  induction k generalizing j n m with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m => rw [Nat.add_zero] at hk; rw [solveTo,solveTo,hk,hk]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [solveTo, solveTo, ih (j+1) (by rw [show j+1+k = j+(k+1) by omega]; exact hk)
          n m (by omega) (by omega)]

lemma positive_cutoff {d : ℕ} (hd : 0 < d) (j : ℕ) :
    ∃ k, ∀ a : ZMod d, factorialBase (j+k) • a = 0 := by
  have h : j+2 ≤ (j+2) * d := Nat.le_mul_of_pos_right _ hd
  refine ⟨(j+2)*d - (j+2), fun a => ?_⟩
  rw [show factorialBase (j + ((j+2)*d - (j+2))) = (j+2)*d by unfold factorialBase; omega,
    nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]

lemma finite_telescope {d : ℕ} (hd : 0 < d) (x : ℕ → ZMod d) :
    ∃! y : ℕ → ZMod d, ∀ i, y i - factorialBase i • y (i+1) = x i := by
  choose k hk using positive_cutoff hd
  let y := fun j => solveTo x (k j+1) j
  have hy (j) : y j - factorialBase j • y (j+1) = x j := by
    let n := k j + k (j+1) + 1
    have e (i t : ℕ) (h : k i < t) : y i = solveTo x t i :=
      solve_stable x i (k i) (hk i) _ _ (Nat.lt_succ_self _) h
    rw [e j (n+1) (by unfold n; omega), e (j+1) n (by unfold n; omega),
      solveTo, add_sub_cancel_right]
  refine ⟨y, hy, ?_⟩
  intro z hz
  funext j
  have eq (i r : ℕ) (h : ∀ a : ZMod d, factorialBase (i+r) • a = 0) : z i = y i := by
    induction r generalizing i with
    | zero =>
      rw [Nat.add_zero] at h
      rw [sub_eq_iff_eq_add.mp (hz _), sub_eq_iff_eq_add.mp (hy _), h, h]
    | succ r ih =>
      rw [sub_eq_iff_eq_add.mp (hz _), sub_eq_iff_eq_add.mp (hy _)]
      rw [ih (i+1) (by rw [show i+1+r = i+(r+1) by omega]; exact h)]
  exact eq j (k j) (hk j)

def residueAt (w : ℕ → ℕ) (i : ℕ) : (Fr Point ⟶ Completion w) →+ Level w i :=
  AddMonoidHom.mk' (fun f => residues f i PUnit.unit) (by
    intro f g
    rw [residues_add, LocallyConstant.add_apply])

lemma residue_ext (hw : ∀ i, 2 ≤ w i) {f g : Fr Point ⟶ Completion w}
    (h : ∀ i, residueAt w i f = residueAt w i g) : f = g := by
  apply reduction_ext hw
  intro i
  apply (pointDiscrete (Level w i)).injective
  exact h i

lemma residue_lift (hw : ∀ i, 2 ≤ w i) (a : ∀ i, Level w i)
    (ha : ∀ i, transition w i (a (i+1)) = a i) :
    ∃ f : Fr Point ⟶ Completion w, ∀ i, residueAt w i f = a i := by
  let u : Family w Point := fun i => LocallyConstant.const Point (a i)
  obtain ⟨f,hf⟩ := residues_surjective hw (x := u) (fun i _ => ha i)
  refine ⟨f,fun i => ?_⟩
  change residues f i PUnit.unit = _
  rw [hf]; rfl

theorem rational_completion_hom (hw : ∀ i, 2 ≤ w i) :
    Subsingleton (disc ℚ ⟶ Completion w) := by
  apply rational_hom_zero
  intro y hy j
  apply residue_ext hw
  intro i
  rw [map_zero]
  have he : (fun k => residueAt w i (y k)) = (fun _ : ℕ => (0 : Level w i)) := by
    apply (finite_telescope (place_pos hw i) 0).unique
    · intro k
      rw [hy k, map_nsmul, sub_self]
      rfl
    · intro k
      rw [smul_zero, sub_zero]
      rfl
  exact congrFun he j

theorem rational_completion_ext (hw : ∀ i, 2 ≤ w i) (n : ℕ) :
    Subsingleton (Ext.{0} (disc ℚ) (Completion w) (n+1)) := by
  cases n with
  | succ n => exact rational_high _ n
  | zero =>
    apply rational_ext_zero
    intro x
    let u (i j : ℕ) := residueAt w i (x j)
    choose v hv using fun i => (finite_telescope (place_pos hw i) (u i)).exists
    have hc (i j) : transition w i (v (i+1) j) = v i j := by
      have he : (fun k => transition w i (v (i+1) k)) = v i := by
        refine (finite_telescope (place_pos hw i) (u i)).unique ?_ (hv i)
        intro k
        rw [← map_nsmul, ← map_sub, hv]
        exact residues_compatible (x k) i PUnit.unit
      exact congrFun he j
    choose y hy using fun j => residue_lift hw (fun i => v i j) (fun i => hc i j)
    refine ⟨y, fun j => residue_ext hw ?_⟩
    intro i
    rw [map_sub, map_nsmul, hy, hy]
    exact hv i j

end CondensedDeepExt
