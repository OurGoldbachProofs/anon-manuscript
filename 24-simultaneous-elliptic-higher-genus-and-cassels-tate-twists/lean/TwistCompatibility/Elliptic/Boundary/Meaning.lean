import TwistCompatibility.Elliptic.Boundary.Space
import TwistCompatibility.Elliptic.Boundary.Profiles

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

open Submodule Module
set_option exponentiation.threshold 2500

theorem column_mem (x : ℕ) (hx : x < 256) (i : Fin 2295) :
    (column x).testBit i.val = true ↔ vec x ∈ space i := by
  have ht : x < table.length := by
    have hh := congrArg List.length coords_all
    simpa using hx.trans_eq (by simpa using hh.symm : 256 = table.length)
  have hn : (table[x]).1 = x := by
    have hmap : x < (table.map Prod.fst).length := by simpa using ht
    have h := List.getElem_map (l := table) (f := Prod.fst) (i := x) (h := hmap)
    rw [← h]
    simp only [coords_all,List.getElem_range]
  have hp := member table[x] (List.getElem_mem ht) i
  rw [hn] at hp
  simpa only [column,List.getElem?_eq_getElem ht,Option.getD_some] using hp.symm

theorem lower (L : List Col) (i : Fin 2295) (j : ℕ) (h : j ≤ (entries L i.val).length) :
    (atLeast j L).testBit i.val = true := by
  have hu : (2^2295-1 : ℕ).testBit i.val = true := by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact i.isLt
  induction L generalizing j with
  | nil =>
    have hj : j = 0 := by simpa [entries] using h
    rw [hj,atLeast]
    exact hu
  | cons p ps ih =>
    cases j with
    | zero => rw [atLeast]; exact hu
    | succ j =>
      simp [atLeast]
      by_cases hp : p.2.testBit i.val = true
      · have he : entries (p::ps) i.val = p.1 :: entries ps i.val := by simp [entries,hp]
        rw [he,List.length_cons,Nat.succ_le_succ_iff] at h
        exact Or.inr ⟨hp,ih j h⟩
      · have he : entries (p::ps) i.val = entries ps i.val := by simp [entries,hp]
        rw [he] at h
        exact Or.inl (ih _ h)

def imageSet (s : Codes) : Set V := {v | ∃ x ∈ s, vec x = v}

theorem hit_zero (s : Codes) (hs : ∀ x ∈ s, x < 256) (i : Fin 2295)
    (h : ∀ x ∈ s, vec x ∉ space i) : (hit s).testBit i.val = false := by
  induction s with
  | nil => simp [hit]
  | cons x xs ih =>
    have h1 := hs x (by simp)
    have h2 := h x (by simp)
    have hz := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [← column_mem _ h1] at h2
    change (column x ||| hit xs).testBit i.val = false
    simp [hz,h2]

theorem fails (s : Codes) (hs : ∀ x ∈ s, x < 256) (i : Fin 2295)
    (h : ¬((space i : Set V) ∩ imageSet s).ncard ≤ 2) : (bad s).testBit i.val = true := by
  apply lower
  let l := entries (s.map (fun x => (x,column x))) i.val
  have hh : ((space i : Set V) ∩ imageSet s) ⊆ ((l.map vec).toFinset : Set V) := by
    rintro _ ⟨hv,x,hx,rfl⟩
    rw [Finset.mem_coe,List.mem_toFinset,List.mem_map]
    refine ⟨x,List.mem_map.mpr ⟨(x,column x),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩,rfl⟩
    · exact List.mem_map.mpr ⟨x,hx,rfl⟩
    · exact (column_mem x (hs x hx) i).mpr hv
  have hg := Set.ncard_le_ncard hh
  rw [Set.ncard_coe_finset] at hg
  exact (show 3 ≤ _ from Nat.lt_of_not_ge h).trans (hg.trans
    ((List.toFinset_card_le (l.map vec)).trans_eq (List.length_map vec)))

def covers (W : Isotropic 4) (a : Profile) (m : ℕ) : Prop :=
  ∀ j (hj : j < a.length), ((W.val : Set V) ∩ imageSet a[j]).ncard ≤ 2 → m.testBit j = true

theorem allowed_mem (i : Fin 2295) (a : Profile) (m : ℕ)
    (ha : ∀ s ∈ a, ∀ x ∈ s, x < 256) (h : covers (enumerate i) a m) :
    (allowed (a.map bad) m).testBit i.val = true := by
  induction a generalizing m with
  | nil =>
    change (2^2295-1 : ℕ).testBit i.val = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact i.isLt
  | cons s ss ih =>
    have hm : covers (enumerate i) ss (m/2) := by
      intro j hj he
      rw [← Nat.testBit_succ]
      exact h j.succ (by simpa using hj) he
    have hh := ih (m/2) (fun t ht => ha t (List.mem_cons_of_mem _ ht)) hm
    rw [List.map_cons,allowed]
    by_cases hn : m % 2 = 0
    · have hf : ¬((space i : Set V) ∩ imageSet s).ncard ≤ 2 := by
        intro hg
        have ht := h 0 (by simp) hg
        simp [hn] at ht
      simp [hn,hh,fails s (ha s (by simp)) i hf]
    · simpa [hn] using hh

def pass (a : Profile) (m : ℕ) (T : Profile) : Prop :=
  ∃ W : Isotropic 4, covers W a m ∧ ∃ s ∈ T, ∀ x ∈ s, vec x ∉ W.val

theorem cannot_reject (a : Profile) (m : ℕ) (T : Profile)
    (ha : ∀ s ∈ a, ∀ x ∈ s, x < 256) (ht : ∀ s ∈ T, ∀ x ∈ s, x < 256) (h : pass a m T) :
    allowed (a.map bad) m &&& rejected T ≠ allowed (a.map bad) m := by
  obtain ⟨W, hw, s, hs, hv⟩ := h
  obtain ⟨i,rfl⟩ := complete.surjective W
  have hh := allowed_mem i _ _ ha hw
  have hz := hit_zero s (ht s hs) i hv
  have hr : (rejected T).testBit i.val = false := by
    clear ht
    induction T with
    | nil => simp at hs
    | cons t ts ih =>
      change (hit t &&& rejected ts).testBit i.val = false
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [hz]
      · simp [ih hs]
  intro he
  have hg := congrArg (fun v : ℕ => v.testBit i.val) he
  simp [hr,hh] at hg

theorem forced_line (a : Profile) (m : ℕ) (ha : ∀ s ∈ a, ∀ x ∈ s, x < 256)
    (he : allowed (a.map bad) m &&& column 36 = allowed (a.map bad) m)
    (W : Isotropic 4) (h : covers W a m) : vec 36 ∈ W.val := by
  obtain ⟨i,rfl⟩ := complete.surjective W
  have hh := allowed_mem i _ _ ha h
  have hg := congrArg (fun v : ℕ => v.testBit i.val) he
  exact (column_mem 36 (by decide) i).mp (by simpa [hh] using hg)

end TwistCompatibility.Elliptic.Boundary
