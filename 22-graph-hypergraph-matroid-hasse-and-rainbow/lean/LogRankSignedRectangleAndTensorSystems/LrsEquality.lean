import LogRankSignedRectangleAndTensorSystems.LrsPartition
import LogRankSignedRectangleAndTensorSystems.LrsCDiscrepancy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X : Type}

theorem identity_binary [DecidableEq X] : Binary (1 : Matrix X X ℝ) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

-- Flip the ith independent bit to count all directed edges crossing a random cut.
def switchBit [DecidableEq X] (i : X) (f : X → Bool) (j : X) : Bool := if i = j then !(f j) else f j

theorem switch_twice [DecidableEq X] (i : X) : Function.Involutive (switchBit i) := by
  intro f
  ext j
  by_cases h : i = j <;> simp [switchBit,h]

variable [Fintype X]

theorem cut_probability [DecidableEq X] (i j : X) :
    2 * (∑ f : X → Bool, if f i = f j then (0 : ℝ) else 1) =
      Fintype.card (X → Bool) * (1 - (1 : Matrix X X ℝ) i j) := by
  by_cases hij : i = j
  · subst j
    simp
  let v := fun f : X → Bool => if f i = f j then (0 : ℝ) else 1
  have e : (∑ f, v (switchBit i f)) = ∑ f, v f :=
    Fintype.sum_equiv (switch_twice i).toPerm _ _ (fun _ => rfl)
  have h (f : X → Bool) : v f + v (switchBit i f) = 1 := by
    cases h1 : f i <;> cases h2 : f j <;> simp [v,switchBit,hij,h1,h2]
  change 2 * (∑ f, v f) = _
  rw [two_mul]
  calc
    _ = ∑ f, (v f + v (switchBit i f)) := by rw [Finset.sum_add_distrib,e]
    _ = _ := by simp [h,hij]

noncomputable def crossing (f : X → Bool) : Matrix X X ℝ :=
  Matrix.of fun i j => if f i = f j then 0 else 1

theorem crossing_bound (W : Matrix X X ℝ) (f : X → Bool) :
    entryPair W (crossing f) ≤ 2 * rectangleNorm W := by
  let a := {x | f x = true}
  let b := {x | f x = false}
  have e : crossing f = tile a b + tile b a := by
    ext i j
    cases hi : f i <;> cases hj : f j <;>
      simp [crossing,tile_apply,bit,a,b,hi,hj]
  rw [e,two_mul]
  have h := add_le_add ((le_abs_self _).trans (rectangleNorm_ge W a b))
    ((le_abs_self _).trans (rectangleNorm_ge W b a))
  simpa only [entryPair,Matrix.add_apply,mul_add,Finset.sum_add_distrib] using h

variable [DecidableEq X]

theorem random_cut_identity (W : Matrix X X ℝ) :
    2 * (∑ f, entryPair W (crossing f)) = Fintype.card (X → Bool) *
      (entryPair W (tile Set.univ Set.univ) - entryPair W 1) := by
  unfold entryPair
  rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [tile_apply, bit_of_mem (Set.mem_univ _), one_mul]
  simp_rw [← Finset.mul_sum]
  rw [mul_left_comm, show 2 * (∑ f, crossing f i j) = _ from cut_probability i j]
  ring

theorem identity_disc [Nonempty X] : 1/9 ≤ disc (1 : Matrix X X ℝ) := by
  refine le_csInf ⟨_,_,uniformTableLaw,rfl⟩ ?_
  rintro _ ⟨μ,hμ,rfl⟩
  let W := weightedSign μ (1 : Matrix X X ℝ)
  have he : entryPair W (tile Set.univ Set.univ) - entryPair W 1 ≤ 4 * rectangleNorm W := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (X → Bool) : ℝ) by positivity)
    rw [← random_cut_identity]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun f _ => crossing_bound W f)
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hs
    linarith only [hs]
  have hw : entryPair W (tile Set.univ Set.univ) - 2 * entryPair W 1 = 1 :=
    weightedSign_mass identity_binary hμ
  have hh := (neg_le_abs _).trans (rectangleNorm_ge W Set.univ Set.univ)
  change 1/9 ≤ rectangleNorm W
  linarith only [hh, hw, he]

theorem discrepancy_wall (k : ℕ) :
    ∃ n : ℕ, ∃ M : Matrix (Fin n) (Fin n) ℝ, Binary M ∧ 1/9 ≤ disc M ∧ k ≤ D M := by
  let n := 2^k
  let : NeZero n := ⟨by unfold n; positivity⟩
  refine ⟨n,1,identity_binary,identity_disc,?_⟩
  have h := mehlhorn_schmidt (M := (1 : Matrix (Fin n) (Fin n) ℝ)) identity_binary
  rwa [Matrix.rank_one,Fintype.card_fin,show n = 2^k from rfl,Nat.clog_pow _ _ (by decide)] at h

end LogRankSignedRectangleAndTensorSystems
