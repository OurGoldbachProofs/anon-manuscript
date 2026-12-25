import Char2Symplectic.Family
import Char2Symplectic.Fiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Frobenius.Family
open Matrix MvPolynomial Universal.Frequency
open Transfer (substDegree principal)
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {D : ℕ} (A : Family ι K D)

/-- A completed chart need only contain a basis. The coordinates can be
extended by zero to the whole chart. -/
theorem coordinatesOn (P : Finset ι) (x : ι → K) (hp : A.Covered P x) (j : ι) :
    ∃ v, A.pivot P x *ᵥ v = (fun i : ↥P => A.val x i j) ∧
      v ⬝ᵥ (fun i : ↥P => A.val x i j) = x j := by
  obtain ⟨Q,hq,hr,he⟩ := hp
  let e := (Subtype.val : ↥Q → ι)
  let u := fun i : ↥Q => (⟨e i,hq i.property⟩ : ↥P)
  let b := fun i => A.val x (e i) j
  let a := A.pivot Q x
  let c := a⁻¹ *ᵥ b
  have hc : a *ᵥ c = b := by
    rw [show c = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he),one_mulVec]
  let w := (∑ i : ↥Q, c i • Pi.single (e i) (1 : K)) - Pi.single j 1
  have eq (k : ι) : (A.val x *ᵥ w) k = (∑ i, c i * A.val x k (e i)) - A.val x k j := by
    simp only [w,mulVec_sub,mulVec_sum,mulVec_smul,mulVec_single_one,
      Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  have hz : A.val x *ᵥ w = 0 := by
    apply Pencil.principalKernel _ e he (by rw [Fintype.card_coe,hr])
    intro i
    rw [eq,sub_eq_zero]
    simpa only [a,b,pivot,mulVec,dotProduct,submatrix_apply,e,mul_comm] using congrFun hc i
  have allRows (k : ι) : (∑ i, c i * A.val x k (e i)) = A.val x k j :=
    sub_eq_zero.mp ((eq k).symm.trans (congrFun hz k))
  refine ⟨∑ i, c i • Pi.single (u i) (1 : K),?_,?_⟩
  · funext i
    simp only [mulVec_sum,mulVec_smul,mulVec_single_one,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
    exact allRows i
  · rw [sum_dotProduct,← A.diagonal x j,← allRows j]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul]
    exact congrArg (c i * ·) (congrArg (fun M => M j (e i)) (A.symmetric x))

theorem mixedFiber {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (P : Finset ι) (y : ↥P → K) (hy : ∀ s, ∀ i : ↥P, g s i = y i)
    (hp : ∀ s, A.Covered P (g s)) :
    Fintype.card S ≤ max 1 ((P.card+1)*D) ^ (Fintype.card ι - P.card) := by
  let F := bind₁ (freeze P y)
  let U := Matrix.of fun (i j : ↥P) => F (A.M i j)
  let b := fun (j : Free P) (i : ↥P) => F (A.M i j)
  have sep (i : ↥P) (j : Free P) : i.val ≠ j.val :=
    fun he => (Finset.mem_compl.mp j.property) (he ▸ i.property)
  have hz (i j : ι) (h : i ≠ j) (k : Free P) : pderiv k (F (A.M i j)) = 0 := by
    let := A.charP
    obtain ⟨f,hf⟩ := A.powered i j h
    rw [hf]
    exact quiet (freeze P y) f k
  have hu (k : Free P) (i j : ↥P) : pderiv k (U i j) = 0 := by
    by_cases h : i.val = j.val
    · simp [U,F,h,A.diag,freeze,j.property]
    exact hz i j h k
  have hdeg (i j : ι) (h : i ≠ j) : (F (A.M i j)).totalDegree ≤ D := by
    refine (substDegree _ ?_ _).trans (A.deg i j h)
    intro k
    unfold freeze
    split <;> simp
  have du (i j : ↥P) : (U i j).totalDegree ≤ D := by
    by_cases h : i.val = j.val
    · simp [U,F,h,A.diag,freeze,j.property]
    exact hdeg i j h
  have hs : Uᵀ = U := by
    apply Matrix.ext
    intro i j
    exact congrArg F (congrArg (fun M => M i j) A.symm)
  have hin : Function.Injective (tail P ∘ g) := by
    intro a b he
    apply hg
    funext i
    by_cases h : i ∈ P
    · exact (hy a ⟨i,h⟩).trans (hy b ⟨i,h⟩).symm
    · exact congrFun he (⟨i,Finset.mem_compl.mpr h⟩ : Free P)
  have base (s : S) : Laurent.Compatible U b (tail P (g s)) := by
    intro j
    have he : (eval (tail P (g s))).mapMatrix U = A.pivot P (g s) := by
      apply Matrix.ext
      intro i l
      exact specialize P y _ (hy s) _
    have hb : eval (tail P (g s)) ∘ b j =
        fun i : ↥P => A.val (g s) i j := funext fun i => specialize P y _ (hy s) _
    rw [he,hb]
    exact A.coordinatesOn P _ (hp s) j
  simpa only [Free,Fintype.card_coe,Finset.card_compl] using
    Laurent.oneFiber U b hs hu (fun k j i => hz i j (sep i j) k) D du
      (fun j i => hdeg i j (sep i j)) (tail P ∘ g) hin base

theorem countByFibers {S T : Type} [Fintype S] [Fintype T] [DecidableEq T] (f : S → T)
    (B : ℕ) (h : ∀ t, Fintype.card {s // f s = t} ≤ B) :
    Fintype.card S ≤ Fintype.card T * B := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

variable [Fintype K]
theorem coverBound {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (r : ℕ) (hn : r ≤ Fintype.card ι)
    (hr : ∀ s, (A.val (g s)).rank ≤ r) :
    Fintype.card S ≤ (Fintype.card ι).choose r * Fintype.card K ^ r *
      (max 1 ((r+1)*D)) ^ (Fintype.card ι - r) := by
  classical
  let T := ↥(Finset.univ.powersetCard r : Finset (Finset ι))
  have sel (s : S) : ∃ P : T, A.Covered P (g s) := by
    obtain ⟨Q,hq,hb⟩ := principal _ (A.symmetric (g s))
    obtain ⟨P,hp,hu,he⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Q)
      (hq.le.trans (hr s)) (by simpa using hn)
    exact ⟨⟨P,Finset.mem_powersetCard.mpr ⟨hu,he⟩⟩,Q,hp,hq,hb⟩
  choose f hf using sel
  rw [mul_assoc]
  have he : Fintype.card T = (Fintype.card ι).choose r := by simp [T]
  rw [← he]
  apply countByFibers f
  intro P
  have hp : P.val.card = r := (Finset.mem_powersetCard.mp P.property).2
  let a := fun (s : {s // f s = P}) (i : ↥P.val) => g s i
  rw [show Fintype.card K ^ r = Fintype.card (↥P.val → K) by simp [hp]]
  apply countByFibers a
  intro y
  conv_rhs => rw [← hp]
  refine A.mixedFiber (fun s : {s // a s = y} => g s.val.val)
    (hg.comp (Subtype.val_injective.comp Subtype.val_injective)) P.val y
    (fun s i => congrFun s.property i) ?_
  · intro s
    have := hf s.val.val
    rw [s.val.property] at this
    exact this

/-- One diagonal perturbation per frozen chart, including all lower ranks. -/
theorem oneShot (r : ℕ) (hn : r ≤ Fintype.card ι) :
    Nat.card {x // (A.val x).rank ≤ r} ≤ (Fintype.card ι).choose r *
      Fintype.card K ^ r * (max 1 ((r+1)*D)) ^ (Fintype.card ι-r) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact A.coverBound Subtype.val Subtype.val_injective r hn (fun x => x.property)

end Char2Symplectic.Frobenius.Family
