import TwistCompatibility.Elliptic.Boundary.IncidenceCheck
import TwistCompatibility.Elliptic.Boundary.Count

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
set_option exponentiation.threshold 2500

open Submodule Module

def bit (b : Bool) : F := if b then 1 else 0

def vec (x : ℕ) : V := fun i => bit (x.testBit i.val)

theorem bit_and (x y : Bool) : bit (x && y) = bit x * bit y := by decide +revert
theorem bit_xor (x y : Bool) : bit (x ^^ y) = bit x + bit y := by decide +revert

theorem ox_eq (x y : ℕ) : form (vec x) (vec y) = bit (ox x y) := by
  simp only [ox, bit_xor, bit_and, form, LinearMap.mk₂_apply, vec]
  rfl

def entries (L : List Col) (i : ℕ) : List ℕ :=
  (L.filter (fun p => p.2.testBit i)).map Prod.fst

theorem ortho {L : List Col} (h : iso L = true) (i x y : ℕ)
    (hx : x ∈ entries L i) (hy : y ∈ entries L i) : form (vec x) (vec y) = 0 := by
  induction L generalizing x y with
  | nil => simp [entries] at hx
  | cons p ps ih =>
    simp only [iso,Bool.and_eq_true,List.all_eq_true] at h
    have he (h0 : p.2.testBit i = true) (z : ℕ) (hz : z ∈ entries ps i) :
        form (vec p.1) (vec z) = 0 := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      obtain ⟨hm,hb⟩ := List.mem_filter.mp hq
      have he := h.1 q hm
      have hne : p.2 &&& q.2 ≠ 0 := by
        intro hh
        have hh' := congrArg (fun v : ℕ => v.testBit i) hh
        simp [h0,hb] at hh'
      simp [hne] at he
      rw [ox_eq, he]
      rfl
    by_cases hp : p.2.testBit i = true
    · have hp' : entries (p::ps) i = p.1 :: entries ps i := by simp [entries,hp]
      rw [hp', List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact alternating _
      · exact he hp _ hy
      · exact alternating.eq_iff.mp (he hp _ hx)
      · exact ih h.2 _ _ hx hy
    · have hp' : entries (p::ps) i = entries ps i := by simp [entries,hp]
      rw [hp'] at hx hy
      exact ih h.2 _ _ hx hy

theorem length_ge (L : List Col) (i j : ℕ) (h : (atLeast j L).testBit i = true) :
    j ≤ (entries L i).length := by
  induction L generalizing j with
  | nil =>
    cases j
    · exact Nat.zero_le _
    · simp [atLeast] at h
  | cons p ps ih =>
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      simp [atLeast] at h
      by_cases hp : p.2.testBit i = true
      · have hp' : entries (p::ps) i = p.1 :: entries ps i := by simp [entries,hp]
        rw [hp', List.length_cons]
        rcases h with h | ⟨_,h⟩
        · exact (ih _ h).trans (Nat.le_succ _)
        · exact Nat.succ_le_succ (ih _ h)
      · have hp' : entries (p::ps) i = entries ps i := by simp [entries,hp]
        rw [hp']
        exact ih _ (h.resolve_right fun ht => hp ht.1)


def signature (L : List Col) (i : ℕ) : List Bool := L.map (fun p => p.2.testBit i)

theorem increasing (L : List Col) (i : ℕ) (h : (sorted L).testBit i = true) :
    signature L i < signature L (i+1) := by
  induction L with
  | nil => simp [sorted] at h
  | cons p ps ih =>
    change (p.2.testBit i :: signature ps i) < (p.2.testBit (i+1) :: signature ps (i+1))
    simp only [sorted, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.add_comm 1 i] at h
    cases hx : p.2.testBit i <;> cases hy : p.2.testBit (i+1) <;> simp [hx,hy] at h
    · exact List.Lex.cons (ih h)
    · exact List.Lex.rel (by decide)
    · exact List.Lex.cons (ih h)

theorem strict : StrictMono (fun i : Fin 2295 => signature table.reverse i.val) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply increasing
  rw [sorted_all, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact i.isLt

theorem vec_inj {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : vec x = vec y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have he : Function.Injective bit := by
      intro a b
      cases a <;> cases b <;> decide
    exact he (congrFun h ⟨i,hi⟩)
  have h8 : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 8 ≤ i)
  rw [Nat.testBit_lt_two_pow (hx.trans_le h8), Nat.testBit_lt_two_pow (hy.trans_le h8)]

theorem entry_sub (i : ℕ) : List.Sublist (entries table i) (List.range 256) := by
  rw [← coords_all]
  exact List.Sublist.map _ (List.filter_sublist)

theorem entry_bound {i x : ℕ} (h : x ∈ entries table i) : x < 256 :=
  List.mem_range.mp ((entry_sub i).subset h)

def points (i : Fin 2295) : Finset V := ((entries table i.val).map vec).toFinset

theorem many (i : Fin 2295) : 16 ≤ (points i).card := by
  have h : ((entries table i.val).map vec).Nodup := by
    apply List.Nodup.map_on (fun _ h _ g => vec_inj (entry_bound h) (entry_bound g))
    exact List.nodup_range.sublist (entry_sub i.val)
  rw [points,List.toFinset_card_of_nodup h,List.length_map]
  apply length_ge
  rw [enough, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact i.isLt

def space (i : Fin 2295) : Submodule F V := span F (points i : Set V)

theorem space_iso (i : Fin 2295) : space i ≤ form.orthogonal (space i) := by
  apply Submodule.span_le.mpr
  intro x hx
  have h : space i ≤ LinearMap.ker (form x) := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Finset.mem_coe, points, List.mem_toFinset, List.mem_map] at hx hy
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ortho incidenceOrthogonal i.val _ _ ha hb
  exact fun y hy => alternating.eq_iff.mp (h hy)

theorem size (i : Fin 2295) : 2 ^ finrank F (space i) = (space i : Set V).ncard := by
  rw [← Nat.card_coe_set_eq]
  change _ = Nat.card (space i)
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]

theorem space_dim (i : Fin 2295) : finrank F (space i) = 4 := by
  have h := Submodule.finrank_mono (space_iso i)
  rw [LinearMap.BilinForm.finrank_orthogonal nonsingular, finrank_pi, Fintype.card_fin] at h
  have hg : 2^4 ≤ 2^finrank F (space i) := by
    rw [size]
    refine (many i).trans ?_
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (Submodule.subset_span)
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hg
  omega

theorem points_exact (i : Fin 2295) : (points i : Set V) = (space i : Set V) := by
  apply Set.eq_of_subset_of_ncard_le Submodule.subset_span
  change (space i : Set V).ncard ≤ _
  rw [← size, space_dim, Set.ncard_coe_finset]
  exact many i

theorem member (p : Col) (h : p ∈ table) (i : Fin 2295) :
    vec p.1 ∈ space i ↔ p.2.testBit i.val = true := by
  change vec p.1 ∈ (space i : Set V) ↔ _
  rw [← points_exact, Finset.mem_coe, points, List.mem_toFinset, List.mem_map]
  have hn : (table.map Prod.fst).Nodup := coords_all.symm ▸ List.nodup_range
  constructor
  · rintro ⟨x,hx,he⟩
    have hb : p.1 < 256 := by
      apply List.mem_range.mp
      rw [← coords_all]
      exact List.mem_map.mpr ⟨p, h,rfl⟩
    have hh := vec_inj (entry_bound hx) hb he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hm,hb'⟩ := List.mem_filter.mp hq
    have eq := List.inj_on_of_nodup_map hn hm h hh
    exact eq ▸ hb'
  · intro hb
    exact ⟨p.1, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨h,hb⟩, rfl⟩, rfl⟩

def enumerate (i : Fin 2295) : Isotropic 4 := ⟨space i, space_dim i, space_iso i⟩

theorem complete : Function.Bijective enumerate := by
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,count_lagrangians]
  refine ⟨?_, rfl⟩
  intro i j h
  have he : space i = space j := congrArg Subtype.val h
  apply strict.injective
  apply List.map_congr_left
  intro p hp
  have hm := List.mem_reverse.mp hp
  apply Bool.eq_iff_iff.mpr
  rw [← member p hm i, ← member p hm j, he]

end TwistCompatibility.Elliptic.Boundary
