module
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Circle
open Finset
variable {n : ℕ}

variable {k : ℕ}
abbrev Orderings (n : ℕ) := Equiv.Perm (Fin n)

def delta (a b : Fin n) := if a.val ≤ b.val then b.val - a.val else n + b.val - a.val

theorem delta_lt (a b : Fin n) : delta a b < n := by unfold delta; split <;> omega

theorem delta_injective (a : Fin n) : Function.Injective (delta a) := by
  intro b c he
  apply Fin.ext
  unfold delta at he
  split_ifs at he <;> omega

theorem delta_onto (a : Fin n) (d : ℕ) (hd : d < n) : ∃ b, delta a b = d := by
  by_cases h : a.val + d < n
  · exact ⟨⟨a.val + d,h⟩,by simp [delta]⟩
  · refine ⟨⟨a.val+d-n,by omega⟩,?_⟩
    unfold delta
    simp only
    split <;> omega

theorem delta_near {a b x : Fin n} (ha : delta a x < k) (hb : delta b x < k) :
    delta a b < k ∨ n < delta a b + k := by
  unfold delta at *
  split_ifs at * <;> omega

theorem delta_opposed {a b c : Fin n} (hk : 2*k ≤ n) (h : delta a c + k = delta a b + n) :
    delta c b = k := by
  unfold delta at *
  split_ifs at * <;> omega

def band (k : ℕ) (a : Fin n) := univ.filter (fun x => delta a x < k)

theorem band_card (hk : k ≤ n) (a : Fin n) : #(band k a) = k := by
  refine Eq.trans ?_ (card_range k)
  refine card_bij (fun x _ => delta a x)
    (fun _ h => mem_range.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ he => delta_injective a he) ?_
  intro d hd
  obtain ⟨b,hb⟩ := delta_onto a d ((mem_range.mp hd).trans_le hk)
  exact ⟨b,mem_filter.mpr ⟨mem_univ _, by rw [hb]; exact mem_range.mp hd⟩,hb⟩

def code (k : ℕ) (a b : Fin n) :=
  if delta a b < k then delta a b else delta a b + k - n

theorem circle_packing (hk : 2*k ≤ n) (S : Finset (Fin n))
    (h : ∀ a ∈ S, ∀ b ∈ S, ¬Disjoint (band k a) (band k b)) : #S ≤ k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  have near (b) (hb : b ∈ S) (c) (hc : c ∈ S) :
      delta b c < k ∨ n < delta b c + k := by
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (h _ hb _ hc)
    exact delta_near (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have avoid (b) (hb : b ∈ S) (c) (hc : c ∈ S) :
      delta a c + k ≠ delta a b + n := by
    intro e
    have he := near c hc b hb
    rw [delta_opposed hk e] at he
    omega
  refine le_trans ?_ (card_range k).le
  apply card_le_card_of_injOn (code k a)
  · intro b hmem
    have h₁ := near a ha b hmem
    have hb := delta_lt a b
    rw [mem_coe, mem_range]
    unfold code
    split <;> omega
  · intro b hb c hc eq
    have h₁ := near a ha b hb
    have h₂ := near a ha c hc
    have h₃ := avoid b hb c hc
    have h₄ := avoid c hc b hb
    apply delta_injective a
    unfold code at eq
    split_ifs at eq <;> omega


theorem permute {s t : Finset (Fin n)} (h : #s = #t) :
    ∃ e : Orderings n, s.map e.toEmbedding = t := by
  let f := equivOfCardEq h
  let g : {x // x ∉ s} ≃ {x // x ∉ t} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [h])
  let e := (Equiv.sumCompl (· ∈ s)).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨e, eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change e x ∈ t
  unfold e
  rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
  exact (f ⟨x,hx⟩).property

def orbitCount (s t : Finset (Fin n)) :=
  #{e : Orderings n | s.map e.toEmbedding = t}

theorem equiprobable {t u : Finset (Fin n)} (h : #t = #u) (s : Finset (Fin n)) :
    orbitCount s t = orbitCount s u := by
  obtain ⟨p,rfl⟩ := permute h
  simp only [orbitCount, card_filter]
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ fun e => ?_
  have he : s.map ((Equiv.mulLeft p) e).toEmbedding =
      (s.map e.toEmbedding).map p.toEmbedding := by rw [map_map]; rfl
  simp only [he, (map_injective p.toEmbedding).eq_iff]

theorem frequency (A : Finset (Finset (Fin n))) (hu : (A : Set (Finset (Fin n))).Sized k)
    (s : Finset (Fin n)) (hs : #s = k) :
    n.choose k * #{e : Orderings n | s.map e.toEmbedding ∈ A} =
      #A * Fintype.card (Orderings n) := by
  let L := (univ : Finset (Fin n)).powersetCard k
  have hsum (T : Finset (Finset (Fin n))) (ht : ∀ t ∈ T, #t = k) :
      #{e : Orderings n | s.map e.toEmbedding ∈ T} = #T * orbitCount s s := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact (sum_congr rfl fun t h => equiprobable ((ht t h).trans hs.symm) s).trans
      (by simp)
  have he := hsum L (fun _ ht => (mem_powersetCard.mp ht).2)
  have hh (e : Orderings n) : s.map e.toEmbedding ∈ L := by simp [L, hs]
  rw [filter_true_of_mem (fun e _ => hh e), card_univ,
      show #L = n.choose k from by simp [L]] at he
  rw [hsum A (fun _ h => hu h), he]
  exact mul_left_comm _ _ _


theorem katona (A : Finset (Finset (Fin n))) (hk : 0 < k) (hn : 2*k ≤ n)
    (hu : (A : Set (Finset (Fin n))).Sized k) (hi : (A : Set (Finset (Fin n))).Intersecting) :
    #A ≤ (n-1).choose (k-1) := by
  let hit := fun a (e : Orderings n) => (band k a).map e.toEmbedding ∈ A
  have packed (e : Orderings n) : #{a : Fin n | hit a e} ≤ k := by
    apply circle_packing hn
    intro a ha b hb hab
    have hh := (mem_filter.mp ha).2
    have hh' := (mem_filter.mp hb).2
    exact hi hh hh' ((disjoint_map e.toEmbedding).mpr hab)
  have hupp : (∑ a, #{e : Orderings n | hit a e}) ≤ Fintype.card (Orderings n) * k := by
    simp only [card_filter]
    rw [sum_comm]
    simpa only [card_filter, sum_const, card_univ, smul_eq_mul] using
      sum_le_sum (s := univ) (fun e _ => packed e)
  have htotal := Nat.mul_le_mul_left (n.choose k) hupp
  rw [mul_sum] at htotal
  have hf (a : Fin n) : n.choose k * #{e : Orderings n | hit a e} =
      #A * Fintype.card (Orderings n) := frequency A hu (band k a) (band_card (by omega) a)
  simp only [hf, sum_const, card_fin, smul_eq_mul] at htotal
  have nn : 0 < n := by omega
  have eq := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel nn, Nat.sub_add_cancel hk] at eq
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < Fintype.card (Orderings n) from Fintype.card_pos)
  apply Nat.le_of_mul_le_mul_left _ nn
  rw [← mul_assoc n ((n-1).choose (k-1)), eq]
  exact htotal.trans (le_of_eq (by ac_rfl))

end BooleanFourierAndSunflowers.Circle
