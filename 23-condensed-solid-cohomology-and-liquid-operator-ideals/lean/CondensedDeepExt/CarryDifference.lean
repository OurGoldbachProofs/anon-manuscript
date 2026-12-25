import CondensedDeep.Cohomology
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
open CategoryTheory LiquidNullSequence CondensedDeep

namespace CondensedDeepExt.Carry

local notation "Fr" => LiquidNullSequence.Free

variable {T : LightProfinite.{0}} {w v : ℕ → ℕ}

/-- Consecutive product in the coefficient sequence beginning at i. -/
def interval (v : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => v i * interval v (i+1) n

variable {A : Type} [AddCommGroup A]

def update (v : ℕ → ℕ) (b a : ℕ → A) : ℕ → A := fun i => b i + v i • a (i+1)

lemma iterate_gap (v : ℕ → ℕ) (b x y : ℕ → A) (n i : ℕ) :
    (update v b)^[n] x i - (update v b)^[n] y i = interval v i n • (x (i+n)-y (i+n)) := by
  induction n generalizing i with
  | zero => simp [interval]
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change b i + v i • _ - (b i + v i • _) = _
    rw [add_sub_add_left_eq_sub,← smul_sub,ih,interval,mul_smul, Nat.succ_add i n]
    rfl

lemma finite_difference {n : ℕ} (h : ∀ i, ∀ a : A, interval v i n • a = 0) :
    Function.Bijective (fun a : ℕ → A => fun i => a i - v i • a (i+1)) := by
  have hc (b x y : ℕ → A) : (update v b)^[n] x = (update v b)^[n] y := by
    funext i
    exact sub_eq_zero.mp ((iterate_gap v b x y n i).trans (h i _))
  have hs (b a : ℕ → A) :
      (fun i => a i - v i • a (i+1)) = b ↔ update v b a = a := by
    rw [funext_iff, funext_iff]
    exact forall_congr' fun _ => sub_eq_iff_eq_add.trans eq_comm
  constructor
  · intro x y he
    let b := fun i => y i - v i • y (i+1)
    exact (Function.iterate_fixed ((hs b x).mp he) n).symm.trans
      ((hc b x y).trans (Function.iterate_fixed ((hs b y).mp rfl) n))
  · intro b
    refine ⟨(update v b)^[n] 0,(hs _ _).mpr ?_⟩
    rw [← Function.iterate_succ_apply' (update v b) n 0,Function.iterate_succ_apply]
    exact hc b _ _

lemma reduce_ext (hw : ∀ i, 2 ≤ w i) {x y : Fr T ⟶ Completion w}
    (h : ∀ i, residues x i = residues y i) : x = y :=
  reduction_ext hw (fun i => (readLC T).injective (h i))

lemma reduce_smul (p : ℕ) (x : Fr T ⟶ Completion w) (n : ℕ) :
    residues (p • x) n = p • residues x n := by
  unfold residues
  rw [Preadditive.nsmul_comp,map_nsmul]

lemma reduce_difference (v : ℕ → ℕ) (a : ℕ → (Fr T ⟶ Completion w)) (n i : ℕ) :
    residues (a i - v i • a (i+1)) n =
      residues (a i) n - v i • residues (a (i+1)) n := by
  unfold residues
  rw [Preadditive.sub_comp,Preadditive.nsmul_comp,map_sub,map_nsmul]

lemma section_difference (T : LightProfinite.{0}) (hw : ∀ i, 2 ≤ w i)
    (h : ∀ n, ∃ k, ∀ i, place w n ∣ interval v i k) :
    Function.Bijective (fun a : ℕ → (Fr T ⟶ Completion w) =>
      fun i => a i - v i • a (i+1)) := by
  have hv (n : ℕ) :
      Function.Bijective (fun a : ℕ → LocallyConstant T (Level w n) =>
        fun i => a i - v i • a (i+1)) := by
    obtain ⟨k,hk⟩ := h n
    apply finite_difference (n := k)
    intro i a
    obtain ⟨m,hm⟩ := hk i
    apply LocallyConstant.ext
    intro t
    rw [LocallyConstant.smul_apply,hm,mul_smul,nsmul_eq_mul]
    change (place w n : ZMod (place w n)) * _ = 0
    rw [ZMod.natCast_self,zero_mul]
  constructor
  · intro x y hxy
    funext i
    apply reduce_ext hw
    intro n
    have he := (hv n).injective (a₁ := fun j => residues (x j) n)
      (a₂ := fun j => residues (y j) n) (by
        funext j
        rw [← reduce_difference,← reduce_difference]
        exact congrArg (fun f => residues f n) (congrFun hxy j))
    exact congrFun he i
  · intro b
    choose a ha using (fun n => (hv n).surjective (fun i => residues (b i) n))
    have he (n i : ℕ) : a n i - v i • a n (i+1) = residues (b i) n := congrFun (ha n) i
    have hc (i : ℕ) : Compatible (w := w) (T := T) (fun n => a n i) := by
      intro n t
      let r := transition w n
      let d := fun j => (a (n+1) j).map r
      have hd : d = a n := by
        apply (hv n).injective
        funext j
        dsimp only
        rw [he]
        apply LocallyConstant.ext
        intro u
        rw [LocallyConstant.sub_apply,LocallyConstant.smul_apply]
        change r (a (n+1) j u) - v j • r (a (n+1) (j+1) u) = _
        rw [← map_nsmul,← map_sub,← LocallyConstant.smul_apply,← LocallyConstant.sub_apply,he]
        exact residues_compatible _ _ _
      exact DFunLike.congr_fun (congrFun hd i) t
    choose x hx using (fun i => residues_surjective hw (hc i))
    refine ⟨x,?_⟩
    funext i
    apply reduce_ext hw
    intro n
    rw [reduce_difference,hx,hx]
    exact he n i

end CondensedDeepExt.Carry
