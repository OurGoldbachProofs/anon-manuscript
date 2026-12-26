import AlgebraicLifting.LogConcave.Replace
import AlgebraicLifting.LogConcave.FanEdges

/-! The index theorem throughout a chamber by induction on the number
of fixed arguments changed from the reference body. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

variable {D : Chamber (n+2) ρ} {U V : Fin (n+1) → ρ → ℝ}

theorem swap_index (D : Chamber (n+2) ρ) (U : Fin (n+1) → ρ → ℝ) (i : Fin (n+1)) :
    IndexOne D.C (restrictSlots D.K (fun k => U (Equiv.swap 0 i k))) ↔
      IndexOne D.C (restrictSlots D.K U) :=
  index_congr fun x _ y _ => slots_swap (fun k => D.K (U k)) 0 i (D.K x) (D.K y)

variable [Fintype ρ]

theorem change_slot (ih : Alexandrov n) (hU : ∀ j, U j ∈ D.C) (hV : ∀ j, V j ∈ D.C)
    (i : Fin (n+1)) (he : ∀ j, j ≠ i → U j = V j)
    (h : IndexOne D.C (restrictSlots D.K U)) :
    IndexOne D.C (restrictSlots D.K V) := by
  have h₀ := (swap_index D U i).mpr h
  apply (swap_index D V i).mp
  let e := Equiv.swap 0 i
  let W := fun j : Fin n => U (e j.succ)
  have h₁ : (fun k => U (Equiv.swap 0 i k)) = Fin.cons (U i) W := by
    funext k
    refine Fin.cases ?_ (fun _ => rfl) k
    simp
  have h₂ : (fun k => V (Equiv.swap 0 i k)) = Fin.cons (V i) W := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    change V (e j.succ) = U (e j.succ)
    apply (he _ _).symm
    have he0 : e 0 = i := Equiv.swap_apply_left 0 i
    exact fun hk => Fin.succ_ne_zero j (e.injective (hk.trans he0.symm))
  rw [h₁] at h₀
  rw [h₂]
  exact replace_front ih (hU i) (hV i) (fun j => hU (e j.succ)) h₀

/-- In dimension three the signed difference test follows directly from the
support matrix. This is the input used before removing the common summand. -/
theorem Fan.support_index (D : Chamber 2 ρ) {V : Fin 1 → ρ → ℝ}
    (hV : ∀ i, V i ∈ D.C) : IndexOne D.C (restrictSlots D.K V) := by
  classical
  obtain ⟨A,ha,_⟩ := Fan.support_matrix_graph (D := D) (hV 0)
  have he (x) (hx : x ∈ D.C) (y) (hy : y ∈ D.C) :
      restrictSlots D.K V x y = Fan.bilinear A x y := by
    rw [← ha.represents x hx y hy,restrictSlots,slots]
    apply congrArg (mixedVolume (ι := Fin 3))
    funext i
    fin_cases i <;> rfl
  apply (index_congr he).mpr
  intro u hu x _ y _
  have h := ha.reverse_cs (hV 0) u (ha.diagonal (hV 0) hu) (x - (1 : ℝ) • y)
  rw [Fan.bilinear_quad ha.symmetric, Fan.bilinear_right] at h
  unfold quad
  simpa only [one_pow, mul_one, one_mul, show Fan.bilinear A x x -
    2 * Fan.bilinear A x y + Fan.bilinear A y y =
      Fan.bilinear A x x + Fan.bilinear A y y - 2 * Fan.bilinear A x y by ring] using h

theorem chamber_index (ih : Alexandrov n) (D : Chamber (n+2) ρ)
    (hV : ∀ j, V j ∈ D.C) :
    IndexOne D.C (restrictSlots D.K V) := by
  by_cases hn : n = 0
  · subst n
    exact Fan.support_index D hV
  let u := V 0
  have hu : u ∈ D.C := hV 0
  suffices ∀ s : Finset (Fin (n+1)), ∀ W : Fin (n+1) → ρ → ℝ,
      (∀ j, W j ∈ D.C) → (∀ j ∉ s, W j = u) → IndexOne D.C (restrictSlots D.K W) by
    exact this univ V hV (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro W _ hw
    rw [show W = (fun _ => u) from funext fun j => hw j (notMem_empty _)]
    exact restrict_diagonal D.family hu
  | insert i s _ hind =>
    intro W hw he
    let U := update W i u
    have hU : ∀ k, U k ∈ D.C := by
      intro k
      unfold U
      rw [update_apply]
      split
      · exact hu
      exact hw _
    refine change_slot ih hU hw i (fun j hj => update_of_ne hj _ _) (hind U hU ?_)
    intro k hk
    by_cases hki : k = i
    · simp [U,hki]
    rw [show U k = W k from update_of_ne hki _ _]
    exact he _ (by simp [hki,hk])

end AlgebraicLifting.LogConcave
