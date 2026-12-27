import GaloisEmbeddingAndMassey.MasseySystems

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Cohomology Finset

variable {n : ℕ} {G R : Type*} [TopologicalSpace G] [CommRing R]
variable {s : Finset (Idx n)} {l r a b i j k : Idx n}

open Dwyer

theorem fewer (c : cell s l r i j)
    (p : ¬(i = l ∧ j = r)) : (gap s i j).card < (gap s l r).card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset c.gap_le]
  obtain ⟨si,sj,li,ij,jr⟩ := c
  rcases li.eq_or_lt with e|e
  · have jr' := lt_of_le_of_ne jr (fun eq => p ⟨e.symm,eq⟩)
    exact ⟨j,mem_filter.mpr ⟨sj,li.trans_lt ij,jr'⟩,fun h => lt_irrefl _ (inside h).2.2⟩
  exact ⟨i,mem_filter.mpr ⟨si,e,ij.trans_le jr⟩,fun h => lt_irrefl _ (inside h).2.1⟩

variable [Group G] [ContinuousMul G]

/-- Define all proper entries from the prescribed characters. -/
theorem fill (short : Vanishing G R n (gap s l r).card)
    (A : Array1 G R n) (closed : ∀ i j, cell s l r i j → gap s i j = ∅ → Closed (A i j)) :
    ∃ B, Proper s l r B ∧ SameEdges s l r A B := by
  suffices step : ∀ t, t ≤ score l r → ∃ B, SameEdges s l r A B ∧
      ∀ i j, cell s l r i j → score i j < t → law s B i j by
    obtain ⟨B,e,h⟩ := step _ le_rfl
    exact ⟨B,fun i j c p => h i j c (c.score_lt p),e⟩
  intro t
  induction t with
  | zero => exact fun _ => ⟨A,fun _ _ _ _ => rfl,fun _ _ _ h => by omega⟩
  | succ t ih =>
    intro bound
    obtain ⟨B,e,h⟩ := ih (Nat.le_of_succ_le bound)
    have update (i j : Idx n) : ∃ f : C1 G R,
        (score i j < t ∨ gap s i j = ∅ → f = B i j) ∧
        (cell s l r i j → score i j = t → δ f = value s B i j) := by
      by_cases u : cell s l r i j ∧ score i j = t
      · obtain ⟨c,eq⟩ := u
        by_cases v : gap s i j = ∅
        · refine ⟨B i j,fun _ => rfl,fun _ _ => ?_⟩
          rw [← e i j c v,value,v,sum_empty]
          exact closed i j c v
        have p : ¬(i = l ∧ j = r) := by
          rintro ⟨rfl,rfl⟩
          omega
        have system : Proper s i j B := fun a b d ne =>
          h a b (c.nested d) (eq ▸ d.score_lt ne)
        obtain ⟨f,hf⟩ := strong_vanishing short s i j
          ⟨c.1,c.2.1,le_rfl,c.2.2.2.1,le_rfl⟩ (fewer c p) B system
        exact ⟨f,fun x => (x.elim (not_lt_of_ge eq.ge) v).elim,fun _ _ => hf⟩
      exact ⟨B i j,fun _ => rfl,fun c d => (u ⟨c,d⟩).elim⟩
    choose D keep new using update
    refine ⟨D,fun a b c g => (e a b c g).trans (keep a b (.inr g)).symm,?_⟩
    intro i j c p
    have val : value s D i j = value s B i j :=
      value_congr c (fun a b _ u => keep a b (.inl (u.trans_le (Nat.le_of_lt_succ p))))
    rw [law,val]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with lt|eq
    · rw [keep i j (.inl lt),h i j c lt]
    exact new i j c eq

variable [Finite R]

/-- Uniform vanishing below the current length yields existence and uniqueness. -/
theorem unique_value (A : Family G R n) (short : Vanishing G R n n)
    (hc : ∀ i j : Idx n, j.val = i.val + 1 → Closed (entry A i j)) :
    ∃ v : H2 G R, product A = {v} := by
  have lower : Vanishing G R n (gap univ 0 (last n)).card := by rwa [gap_card]
  have step : ∀ i j, cell univ 0 (last n) i j → gap univ i j = ∅ → Closed (entry A i j) := by
    intro i j c e
    apply hc
    have ij := c.2.2.2.1
    by_contra z
    have y : i.val+1 < j.val := by unfold Idx at *; omega
    let k : Idx n := ⟨i.val+1,y.trans j.isLt⟩
    have km : k ∈ gap univ i j :=
      mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _,y⟩
    rw [e] at km
    exact notMem_empty _ km
  obtain ⟨B,p,edge⟩ := fill (s := univ) (l := 0) (r := last n) lower (entry A) step
  have h := assemble_valid p
  have adj (i j : Idx n) (ij : j.val = i.val + 1) : entry A i j = entry (assemble B) i j := by
    have lt := show i < j from Fin.lt_def.mpr (by omega)
    rw [assemble_entry B lt]
    apply edge i j ⟨mem_univ _,mem_univ _,Fin.zero_le _,lt,Fin.le_last _⟩
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨_,ik,kj⟩ := inside hk
    unfold Idx at *
    omega
  refine ⟨obstruction h,?_⟩
  ext v
  constructor
  · rintro ⟨C,hC,ad,rfl⟩
    exact unique_obstruction hC h short (fun i j ij => (ad i j ij).symm.trans (adj i j ij))
  · rintro (e : v = obstruction h)
    exact ⟨_,h,adj,e⟩


end Massey
end GaloisEmbeddingAndMassey
