import GraphMatroidZenithCore.CliqueInstance
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Clique reduces to the determinant-one and nonsingular boundary problems.
The same construction also gives a bijection with ordered cliques. -/

namespace GraphMatroidZenith
open Matrix

set_option synthInstance.maxSize 1024

noncomputable def switchPerm {I : Type} [Fintype I] {k s : ℕ} (C : SwitchOrder I k s) :
    Equiv.Perm I :=
  Equiv.ofBijective _ (priorSwitch_bijective C)

/-- Two occurrences communicate around the cycle precisely when their slots agree. -/
theorem switchSameCycle {I : Type} [Fintype I] {k s : ℕ} (C : SwitchOrder I k s) (x y : I) :
    (switchPerm C).SameCycle x y ↔ C.slot x = C.slot y := by
  classical
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => rw [pow_zero,Equiv.Perm.one_apply]
    | succ i ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ih.trans (priorSwitch_spec C _).1.symm
  · intro h
    obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => C.slot i = C.slot x) C.time ⟨x,by simp⟩
    have he := (Finset.mem_filter.mp hz).2
    have hfirst : IsFirstSwitch C z := fun i hi =>
      hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans he⟩)
    have hc := switch_const C ((switchPerm C).SameCycle x)
      (fun _ => propext Equiv.Perm.sameCycle_apply_right.symm) z hfirst
    exact ((hc x he.symm).trans (hc y (he.trans h).symm).symm).mp Equiv.Perm.SameCycle.rfl

theorem incidence_balance {I K : Type} [Fintype I] [DecidableEq I] [Field K] {k s : ℕ}
    (C : SwitchOrder I k s) (x : I → K) (j : Fin k) :
    ∑ i with C.slot i = j, (cycleIncidence C K).mulVec x i = 0 := by
  let f (i : I) := if C.slot i = j then x i else 0
  have h : (∑ i, f (priorSwitch C i)) = ∑ i, f i := Equiv.sum_comp (switchPerm C) f
  simp only [f,(priorSwitch_spec C _).1] at h
  simp only [incidence_mul,Finset.sum_sub_distrib,Finset.sum_filter,h,sub_self]

def BoundarySolution {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (A L : Matrix I I K) (b x : I → K) : Prop :=
  L.mulVec x = b ∧ (A + diagonal x).det = 1

variable {n k q : ℕ} (G : SimpleGraph (Fin n)) [Fact q.Prime]

def encodeClique (α : ZMod q) (f : Fin k → Fin n) : CliqueSwitch G k q → ZMod q :=
  instantiateSwitches G α (fun i => ↑(f i).val)

theorem encodeClique_injective (hn : 2 ≤ n) (hq : 8*n^2 < q) (α : ZMod q) :
    Function.Injective (encodeClique G (k:=k) α) := by
  intro f g h
  have e := cliqueLinear_unique G hn hq α h
  have hnq : n ≤ q := by nlinarith only [hn,hq]
  exact funext fun i => cliqueCast_inj hnq (congrFun e i)

variable [DecidableRel G.Adj] {α : ZMod q}

theorem cliqueSolution_iff (o : StageOrder G k q) (hq : n ≤ q) (ha : SeparatesPairs n α)
    (x : CliqueSwitch G k q → ZMod q) :
    BoundarySolution (cliqueMatrix G k q) (cliqueLinear G o) (cliqueBoundary G o α) x ↔
      ∃ f, OrderedClique G k f ∧ x = encodeClique G α f := by
  unfold BoundarySolution
  rw [cliqueLinear_param]
  constructor
  · rintro ⟨⟨y,rfl⟩,he⟩
    obtain ⟨f,hf,rfl⟩ := (accepted_iff G ha hq y).mp ((cliqueReadout G α y).1.mp he)
    exact ⟨f,hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    let y : Fin k → ZMod q := fun i => ↑(f i).val
    exact ⟨⟨y,rfl⟩,(cliqueReadout G α y).1.mpr ((accepted_iff G ha hq y).mpr ⟨f,hf,rfl⟩)⟩

theorem cliqueDet_iff (o : StageOrder G k q) (α : ZMod q) (x : CliqueSwitch G k q → ZMod q)
    (hx : (cliqueLinear G o).mulVec x = cliqueBoundary G o α) :
    (cliqueMatrix G k q + diagonal x).det = 1 ↔ (cliqueMatrix G k q + diagonal x).det ≠ 0 := by
  obtain ⟨y,rfl⟩ := (cliqueLinear_param G o α x).mp hx
  exact (cliqueReadout G α y).1.trans (cliqueReadout G α y).2.symm

theorem cliqueBoundary_iff (o : StageOrder G k q) (hq : n ≤ q) (ha : SeparatesPairs n α) :
    (∃ t, G.IsNClique k t) ↔
    (∃ x, BoundarySolution (cliqueMatrix G k q) (cliqueLinear G o) (cliqueBoundary G o α) x) := by
  rw [← orderedClique_iff]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,(cliqueSolution_iff G o hq ha _).mpr ⟨f,hf,rfl⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨f,hf,_⟩ := (cliqueSolution_iff G o hq ha x).mp hx
    exact ⟨f,hf⟩

theorem cliqueBoundary_nonsingular (o : StageOrder G k q) (hq : n ≤ q)
    (ha : SeparatesPairs n α) :
    (∃ t, G.IsNClique k t) ↔
    (∃ x, (cliqueLinear G o).mulVec x = cliqueBoundary G o α ∧
      (cliqueMatrix G k q + diagonal x).det ≠ 0) := by
  rw [cliqueBoundary_iff G o hq ha]
  exact exists_congr fun x => and_congr_right (cliqueDet_iff G o α x)

theorem cliqueBoundary_bijection (o : StageOrder G k q) (hn : 2 ≤ n)
    (hq : 8*n^2 < q) (ha : SeparatesPairs n α) :
    Set.BijOn (encodeClique G α) {f | OrderedClique G k f}
      {x | BoundarySolution (cliqueMatrix G k q) (cliqueLinear G o) (cliqueBoundary G o α) x} := by
  have hnq : n ≤ q := by nlinarith only [hn,hq]
  refine ⟨fun f hf => (cliqueSolution_iff G o hnq ha _).mpr ⟨f,hf,rfl⟩,
    (encodeClique_injective G hn hq α).injOn,?_⟩
  intro x hx
  obtain ⟨f,hf,hfx⟩ := (cliqueSolution_iff G o hnq ha x).mp hx
  exact ⟨f,hf,hfx.symm⟩

/-- The graph parameter k is independent of q. Any order of the individual tests works. -/
theorem cliqueReduction (k : ℕ) (hn : 2 ≤ n) :
    ∃ q : ℕ, ∃ hp : q.Prime, 8*n^2 < q ∧ q < 16*n^2 ∧
    (let _ : Fact q.Prime := ⟨hp⟩
     ∃ α : ZMod q, SeparatesPairs n α ∧
       Fintype.card (CliqueSwitch G k q) ≤ (k*q + 2*(k^2*n^2))*(q-1) ∧
       Fintype.card (SwitchTime (CliqueSwitch G k q) (Fintype.card (CliqueStage G k q))) ≤
         ((k*q + 2*(k^2*n^2))*(q-1))^2 ∧
       MatchingMatrix (cliqueMatrix G k q) ∧
       Nonempty (StageOrder G k q) ∧
       ∀ o : StageOrder G k q,
         Function.Bijective (priorSwitch (cliqueOrder G o)) ∧
         (∀ i, priorSwitch (cliqueOrder G o) i ≠ i) ∧
         (∀ i j, (switchPerm (cliqueOrder G o)).SameCycle i j ↔ cliqueSlot G i = cliqueSlot G j) ∧
         (∀ j : Fin k, ∑ i with cliqueSlot G i = j, cliqueBoundary G o α i = 0) ∧
         JointPath (cliqueMatrix G k q) (cliqueLinear G o)
           (switchBags (cliqueOrder G o)) (2*k+2) ∧
         ((∃ t, G.IsNClique k t) ↔ ∃ x, (cliqueLinear G o).mulVec x = cliqueBoundary G o α ∧
           (cliqueMatrix G k q + diagonal x).det = 1) ∧
         ((∃ t, G.IsNClique k t) ↔ ∃ x, (cliqueLinear G o).mulVec x = cliqueBoundary G o α ∧
           (cliqueMatrix G k q + diagonal x).det ≠ 0)) := by
  obtain ⟨q,hp,hq,hup⟩ := cliquePrime n hn
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := cliqueSeparate hn hq
  have hnq : n ≤ q := by nlinarith only [hn,hq]
  refine ⟨q,hp,hq,hup,a,ha,cliqueSwitch_size G,cliqueBag_count G,testMatrix_matching,
    ⟨Fintype.equivFin _⟩,?_⟩
  intro o
  exact ⟨priorSwitch_bijective _,cliquePrior_ne G hn hq o,
    switchSameCycle (cliqueOrder G o),incidence_balance (cliqueOrder G o) (cliqueShift G a),
    cliquePath G o,
    cliqueBoundary_iff G o hnq ha,cliqueBoundary_nonsingular G o hnq ha⟩

end GraphMatroidZenith
