import AlgebraicLifting.CharTwo.Generic
import AlgebraicLifting.CharTwo.Isotropic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer.Restricted
open AlgebraicLifting.CharTwo.Graph
variable {K F : Type} [Field K] [Field F] {k : ℕ}

abbrev Family (K : Type) (k : ℕ) := Fin k → V K

section
variable (W : Matrix (Fin k) (Fin k) K) (e : Fin k → K)
    (C : Fin k → V K ≃ₗ[K] V K)

lemma interchange (v w : Family K k) :
    ∑ i, pairing W e C v w i = ∑ i, pairing W e C w v i := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [pairing,pair]
  ring

lemma spanOrthog (S : Set (Family K k)) (w : Family K k)
    (h : ∀ v ∈ S, ∑ i, pairing W e C v w i = 0)
    (v : Family K k) (hv : v ∈ Submodule.span K S) :
    ∑ i, pairing W e C v w i = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [pairing,row,pair]
  | add x y _ _ hx hy =>
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hr : row (W i) (x + y) = row (W i) x + row (W i) y := by
      simpa using row_linear (W i) x y 1 1
    simp only [pairing,hr,Pi.add_apply,map_add,pair]
    ring
  | smul t x _ hx =>
    rw [← mul_zero t, ← hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pairing,Data.row_smul,Pi.smul_apply,map_smul,pair_smul_left]
    ring

lemma spanIso (S : Set (Family K k))
    (h : ∀ v ∈ S, ∀ w ∈ S, ∑ i, pairing W e C v w i = 0)
    (v : Family K k) (hv : v ∈ Submodule.span K S)
    (w : Family K k) (hw : w ∈ Submodule.span K S) :
    ∑ i, pairing W e C v w i = 0 := by
  apply spanOrthog W e C S w _ v hv
  intro x hx
  rw [interchange]
  apply spanOrthog W e C S x _ w hw
  exact fun y hy => h y hy x hx
end

-- Scalar extension and restriction use the coordinate maps of GraphLift.
def System.baseChange (D : System F k) (f : F →+* K) : System K k where
  e i := f (D.e i)
  s i := f (D.s i)
  W := D.W.map f
  C i := extendEquiv f (D.C i)
  L := Submodule.span K (Set.range fun v : ↥D.L => fun i => vecMap f (v.val i))
  iso := by
    apply spanIso
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    have h := congrArg f (D.iso v.val v.property w.val w.property)
    rw [map_zero,map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    change pair (extendEquiv f (D.C i) (vecMap f (v.val i)))
        (extendEquiv f (D.C i) (row (fun j => f (D.W i j)) (fun j => vecMap f (w.val j)))) +
      pair (extendEquiv f (D.C i) (row (fun j => f (D.W i j)) (fun j => vecMap f (v.val j))))
        (extendEquiv f (D.C i) (vecMap f (w.val i))) + _ = _
    simp only [vecMap_row,extend_apply,pairing,pair,vecMap,map_add,map_mul]

theorem System.restrictGood (D : System F k) (f : F →+* K) {z : Fin k → F}
    (h : (D.baseChange f).Good (fun i => f (z i))) : D.Good z := by
  intro v hv hsol
  have hz : (fun i => vecMap f (v i)) = 0 := by
    apply h
    · exact Submodule.subset_span (Set.mem_range_self (f :=
        fun w : ↥D.L => fun i => vecMap f (w.val i)) ⟨v,hv⟩)
    · intro i
      change extendEquiv f (D.C i) (row (fun j => f (D.W i j)) _) =
        (A (f (D.s i)) (f (D.e i)) (f (z i))).mulVec (extendEquiv f (D.C i) (vecMap f (v i)))
      rw [vecMap_row, extend_apply, extend_apply, vecMap_graph]
      exact congrArg (vecMap f) (hsol i)
  ext i j
  apply f.injective
  simpa [vecMap] using congrFun (congrFun hz i) j

theorem System.selectLarge [CharP K 2] [Fintype K] (D : System K k)
    (hc : ∀ i a b, pair (D.C i a) (D.C i b) = pair a b)
    (he : ∀ i, D.e i ^ 2 = D.e i)
    (hb : Directed.Net.threshold k < Fintype.card K) : ∃ z, D.Good z := by
  let N : Directed.Net (Fin k) K := ⟨D.W - Matrix.diagonal D.s,D.e,D.C,hc,he⟩
  obtain ⟨z,hz⟩ := N.select (by simpa using hb)
  refine ⟨z, fun v _ hv => hz v fun i => ?_⟩
  change D.C i (row ((D.W - Matrix.diagonal D.s) i) v) =
    (A 0 (D.e i) (z i)).mulVec (D.C i (v i))
  rw [Data.row_sub, Data.row_diagonal, map_sub, map_smul,
    show D.C i (row (D.W i) v) = _ from hv i, Data.graphShift, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_cancel_right]

/-- Arbitrary directed W and any globally isotropic domain, including dimension zero. -/
theorem universalBinary (D : System (ZMod 2) k)
    (hc : ∀ i a b, pair (D.C i a) (D.C i b) = pair a b) :
    ∃ b, D.Good b := by
  let a := Directed.Net.threshold k + 1
  let T := GaloisField 2 a
  let : Fintype T := Fintype.ofFinite T
  have hp : Directed.Net.threshold k < Fintype.card T := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (Nat.succ_ne_zero _)]
    exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  let f := ZMod.castHom (dvd_refl 2) T
  let E := D.baseChange f
  have he (i : Fin k) : E.e i ^ 2 = E.e i := by
    have h : ∀ x : ZMod 2, x ^ 2 = x := by decide
    exact (map_pow f (D.e i) 2).symm.trans (congrArg f (h _))
  obtain ⟨b,hb⟩ := binaryDescent E
    (E.selectLarge (fun i => extend_symp f (D.C i) (hc i)) he hp)
  have heq : (fun i => if b i = 0 then (0 : T) else 1) = fun i => f (b i) := by
    funext i
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h (b i) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq] at hb
  exact ⟨b, D.restrictGood f hb⟩

end AlgebraicLifting.CharTwo.Transfer.Restricted
