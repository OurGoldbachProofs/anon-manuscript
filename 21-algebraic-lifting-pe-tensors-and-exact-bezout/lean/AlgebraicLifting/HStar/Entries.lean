import AlgebraicLifting.LogConcave.Polar
import AlgebraicLifting.HStar.Roof

/-! Coordinate expansions of the support polarization. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open AlgebraicLifting.LogConcave LogConcave.Fan

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {d : ℕ} {α : Type}

namespace Cap

abbrev Idx (d : ℕ) := Fin (d+1)
abbrev Word (d : ℕ) (α : Type) := Idx d → Option α
abbrev Tuple (d : ℕ) (α : Type) := Idx d → Option α → ℝ
variable {v : α → Fin d → ℝ} {o : α} [Fintype α] [DecidableEq α]
variable {B : Cap v o} {q : U d}
variable {I : Finset (Idx d)}

def atom (i : Option α) : Option α → ℝ := Pi.single i 1
def atoms (a : Word d α) : Tuple d α := fun j => atom (a j)

theorem atom_sum (w : Option α → ℝ) : ∑ i, w i • atom i = w := by
  simp only [atom, ← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]

theorem expand_slot (p : ChamberPolar B.D) (A : Tuple d α) (j : Idx d) (w : Option α → ℝ) :
    p.T (update A j w) = ∑ i, w i * p.T (update A j (atom i)) := by
  conv => lhs; rw [← atom_sum w]
  rw [MultilinearMap.map_update_sum]
  apply sum_congr rfl
  intro i _
  rw [MultilinearMap.map_update_smul]
  rfl

theorem pure_witness (p : ChamberPolar B.D) (s : Finset (Idx d))
    (A : Tuple d α) (h : p.T A ≠ 0) (a : Word d α) (ha : ∀ j ∉ s, A j = atom (a j)) :
    ∃ b : Word d α, p.T (atoms b) ≠ 0 ∧ ∀ j ∉ s, b j = a j := by
  induction s using Finset.induction_on generalizing A a with
  | empty =>
    refine ⟨a,?_,fun _ _ => rfl⟩
    rw [show atoms a = A from funext fun j => (ha j (notMem_empty _)).symm]
    exact h
  | insert j s hj ih =>
    have ex : ∃ i, p.T (update A j (atom i)) ≠ 0 := by
      by_contra! he
      apply h
      have e := expand_slot p A j (A j)
      rw [update_eq_self] at e
      rw [e]
      exact sum_eq_zero fun i _ => by rw [he, mul_zero]
    obtain ⟨i,hi⟩ := ex
    have he (k) (hk : k ∉ s) :
        update A j (atom i) k = atom (update a j i k) := by
      by_cases e : k = j
      · simp [e]
      rw [update_of_ne e, update_of_ne e]
      exact ha _ (by simp [e,hk])
    obtain ⟨b,hb,hb'⟩ := ih _ hi _ he
    refine ⟨b,hb,fun k hk => ?_⟩
    simp only [mem_insert, not_or] at hk
    rw [hb' _ hk.2, update_of_ne hk.1]

def Test (_B : Cap v o) :=
  {A : Tuple d α // ∃ i, v i ∈ interior (convexHull ℝ (Set.range v)) ∧ A 0 = atom (some i)}

def entry (p : ChamberPolar B.D) (I : Finset (Idx d)) (A : Tuple d α) (W : B.Test) :=
  p.T (I.piecewise A W.val)

theorem entry_expand (p : ChamberPolar B.D) {j : Idx d} (hj : j ∈ I)
    (A : Tuple d α) (w : Option α → ℝ) :
    entry p I (update A j w) = ∑ i, w i • entry p I (update A j (atom i)) := by
  funext W
  have e (u : Option α → ℝ) : I.piecewise (update A j u) W.val =
      update (I.piecewise A W.val) j u := by
    funext k
    by_cases h : k = j <;> simp [Finset.piecewise,h,hj]
  simp only [entry, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact expand_slot p _ _ _

theorem located (p : ChamberPolar B.D) (hd : B.downward q) (hz : 0 ∉ I) (a : Word d α)
    (ha : entry p I (atoms a) ≠ 0) :
    ∃ x ∈ B.roof, (∀ j ∈ I, a j ∈ active B.D.L B.h x) ∧ B.negative q x ⊆ I.image a := by
  obtain ⟨W,hW⟩ := Function.ne_iff.mp ha
  obtain ⟨i,hi,hi'⟩ := W.property
  have he (j) (hj : j ∉ (insert 0 I)ᶜ) :
      I.piecewise (atoms a) W.val j = atom (update a 0 (some i) j) := by
    simp only [mem_compl, not_not, mem_insert] at hj
    rcases hj with rfl|hj
    · simp [piecewise,hz,hi']
    have hne : j ≠ 0 := fun e => hz (e ▸ hj)
    simp [piecewise, hj, hne, atoms]
  obtain ⟨b,hb,hb'⟩ := pure_witness p _ _ hW _ he
  obtain ⟨x,hx,hx'⟩ := p.support _ B.mem b hb
  have hact (j) (hj : j ∈ I) : a j ∈ active B.D.L B.h x := by
    have e : j ≠ 0 := fun e => hz (e ▸ hj)
    have h := hx' j
    rw [hb' j (by simp [hj]), update_of_ne e] at h
    exact h
  have hn : none ∉ I.image a := by
    rintro he'
    obtain ⟨j,hj,hj'⟩ := mem_image.mp he'
    have h := hx' 0
    rw [hb' 0 (by simp), update_self] at h
    exact B.separate _ hi ⟨x,hx.1,h,hj' ▸ hact j hj⟩
  obtain ⟨y,hy,hy',hn'⟩ := maximize hd _ hn ⟨x,hx.1,by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact hact _ hj⟩
  exact ⟨y,hy,fun j hj => hy' _ (mem_image_of_mem a hj),hn'⟩

end Cap
end AlgebraicLifting.HStar
