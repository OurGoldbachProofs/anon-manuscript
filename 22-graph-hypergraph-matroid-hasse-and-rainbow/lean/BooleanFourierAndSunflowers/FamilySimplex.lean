module
public import BooleanFourierAndSunflowers.FamilyShift

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset
open scoped FinsetFamily

variable {n k : ℕ} {A : Finset (Finset (Fin n))} {p q : Fin n} {S : Finset (Fin n)}

def twoCover (p q : Fin n) (A : Finset (Finset (Fin n))) : Prop :=
  ∀ s ∈ A, p ∈ s ∨ q ∈ s

theorem centreAfterShift (hne : p ≠ q) (hn : noCentre A) (hc : ¬noCentre (shift p q A)) :
    twoCover p q A := by
  unfold noCentre at hc
  push Not at hc
  obtain ⟨x, hx⟩ := hc
  have he : x = p := by
    obtain ⟨s, hs, hxs⟩ := hn x
    have hcomp : UV.compress {p} {q} s ∈ shift p q A := UV.compress_mem_compression hs
    have h : p ∉ s ∧ q ∈ s := by
      by_contra h
      exact hxs (hx s (by
        simpa only [UV.compress, disjoint_singleton_left, singleton_subset_iff, ite_eq_right h]
          using hcomp))
    rw [moveEq hne h.1 h.2] at hcomp
    exact (mem_insert.mp (hx _ hcomp)).resolve_right fun hy => hxs (mem_erase.mp hy).2
  subst x
  intro s hs
  by_cases hq : q ∈ s
  · exact .inr hq
  · exact .inl (hx _ ((mem_shift hne).mpr (.inl ⟨hs, fun _ h => (hq h).elim⟩)))

def tailPoints (p q : Fin n) := (univ : Finset (Fin n)) \ {p,q}

theorem mem_tail {i : Fin n} : i ∈ tailPoints p q ↔ i ≠ p ∧ i ≠ q := by
  simp [tailPoints]

theorem tailShift (ha : (A : Set (Finset (Fin n))).Sized k)
    (hi : (A : Set (Finset (Fin n))).Intersecting) (hn : noCentre A) (h : twoCover p q A) :
    ∃ F : Finset (Finset (Fin n)), #F = #A ∧
      ((F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧
      twoCover p q F ∧ (∃ s ∈ F, p ∉ s) ∧ (∃ t ∈ F, q ∉ t)) ∧
      shifted Fin.val (tailPoints p q) F := by
  apply reachShifted Fin.val (tailPoints p q) _ ⟨ha, hi, h, hn p, hn q⟩
  rintro F ⟨hu, hf, hc, hp, hq⟩ i h₁ j h₂ hij
  have hne : i ≠ j := fun he => hij.ne (congrArg Fin.val he)
  obtain ⟨hip, hiq⟩ := mem_tail.mp h₁
  obtain ⟨hjp, hjq⟩ := mem_tail.mp h₂
  have miss (x : Fin n) (hix : i ≠ x) (hx : ∃ s ∈ F, x ∉ s) :
      ∃ s ∈ shift i j F, x ∉ s := by
    obtain ⟨s, hs, hxs⟩ := hx
    by_cases hh : i ∉ s ∧ j ∈ s
    · exact ⟨_, (mem_shift hne).mpr (.inr ⟨s, hs, hh.1, hh.2, rfl⟩), by simp [Ne.symm hix, hxs]⟩
    · exact ⟨_, (mem_shift hne).mpr (.inl ⟨hs, fun a b => (hh ⟨a,b⟩).elim⟩), hxs⟩
  refine ⟨shiftSized _ _ hu, shiftIntersecting hne hf, ?_, miss p hip hp, miss q hiq hq⟩
  intro s hs
  rcases (mem_shift hne).mp hs with ⟨hs', _⟩ | ⟨t, ht, _, _, rfl⟩
  · exact hc _ hs'
  · rcases hc _ ht with h | h
    · exact .inl (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hjp, h⟩))
    · exact .inr (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hjq, h⟩))

/-- After shifting off a two-point cover, the lightest exclusive sets have the same tail. -/
theorem sharedTail (ha : (A : Set (Finset (Fin n))).Sized k) (h : twoCover p q A)
    (hp : ∃ s ∈ A, p ∉ s) (hq : ∃ t ∈ A, q ∉ t)
    (hs : shifted Fin.val (tailPoints p q) A) :
    ∃ s ∈ A, ∃ t ∈ A, p ∉ s ∧ q ∉ t ∧ s.erase q = t.erase p := by
  let Q := fun x => A.filter fun s => x ∉ s
  let wt := fun s : Finset (Fin n) => ∑ i ∈ s, i.val
  obtain ⟨s, h₁, hmin⟩ := exists_min_image (Q p) wt (by simpa [Q, Finset.Nonempty] using hp)
  obtain ⟨t, h₂, hmin'⟩ := exists_min_image (Q q) wt (by simpa [Q, Finset.Nonempty] using hq)
  obtain ⟨hsa, hps⟩ := mem_filter.mp h₁
  obtain ⟨hta, hqt⟩ := mem_filter.mp h₂
  have hpt := (h _ hta).resolve_right hqt
  have hqs := (h _ hsa).resolve_left hps
  refine ⟨s, hsa, t, hta, hps, hqt, ?_⟩
  have he : #(s.erase q) = #(t.erase p) := by
    rw [card_erase_of_mem hqs, card_erase_of_mem hpt, ha hsa, ha hta]
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := not_subset.mp
    (fun h => hn (eq_of_subset_of_card_le h he.ge))
  obtain ⟨j, hj, hj'⟩ := not_subset.mp
    (fun h => hn (eq_of_subset_of_card_le h he.le).symm)
  obtain ⟨hiq, his⟩ := mem_erase.mp hi
  obtain ⟨hjp, hjt⟩ := mem_erase.mp hj
  have hip : i ≠ p := by rintro rfl; exact hps his
  have hjq : j ≠ q := by rintro rfl; exact hqt hjt
  have hit : i ∉ t := fun hh => hi' (mem_erase.mpr ⟨hip, hh⟩)
  have hjs : j ∉ s := fun hh => hj' (mem_erase.mpr ⟨hjq, hh⟩)
  have hiu := mem_tail.mpr ⟨hip, hiq⟩
  have hju := mem_tail.mpr ⟨hjp, hjq⟩
  rcases lt_or_ge i.val j.val with hij | hij
  · exact (weightExchange (r := Fin.val) hij hit hjt).not_ge
      (hmin' _ (mem_filter.mpr ⟨hs _ hiu _ hju hij t hta hit hjt, by simp [Ne.symm hiq, hqt]⟩))
  · have hji : j.val < i.val := lt_of_le_of_ne hij
      (fun he => hjs (Fin.ext he ▸ his))
    exact (weightExchange (r := Fin.val) hji hjs his).not_ge
      (hmin _ (mem_filter.mpr ⟨hs _ hju _ hiu hji s hsa hjs his, by simp [Ne.symm hjp, hps]⟩))

theorem completeSimplex (ha : (A : Set (Finset (Fin n))).Sized k)
    (hi : (A : Set (Finset (Fin n))).Intersecting) (h : twoCover p q A)
    {s t : Finset (Fin n)} (hsa : s ∈ A) (hta : t ∈ A)
    (hps : p ∉ s) (hqt : q ∉ t) (he : s.erase q = t.erase p) :
    ∃ S : Finset (Fin n), #S = k + 1 ∧
      ((↑(A ∪ S.powersetCard k)) : Set (Finset (Fin n))).Intersecting := by
  let S := insert p s
  have hpt := (h _ hta).resolve_right hqt
  have hqs := (h _ hsa).resolve_left hps
  have ht : S = insert q t := by
    change insert p s = _
    calc
      _ = insert p (insert q (s.erase q)) := by rw [insert_erase hqs]
      _ = _ := by rw [he, insert_comm, insert_erase hpt]
  have aux (u) (hu : u ∈ A ∪ S.powersetCard k) : u ∈ A ∨ p ∈ u ∧ q ∈ u := by
    obtain hu | hu := mem_union.mp hu
    · exact .inl hu
    obtain ⟨hu, hc⟩ := mem_powersetCard.mp hu
    by_cases hp : p ∈ u
    · by_cases hq : q ∈ u
      · exact .inr ⟨hp, hq⟩
      · rw [ht] at hu
        have hu' : u ⊆ t := fun i him => (mem_insert.mp (hu him)).resolve_left
          (fun h => hq (h ▸ him))
        exact .inl ((eq_of_subset_of_card_le hu' ((ha hta).trans hc.symm).le).symm ▸ hta)
    · have hu' : u ⊆ s := fun i him => (mem_insert.mp (hu him)).resolve_left
        (fun h => hp (h ▸ him))
      exact .inl ((eq_of_subset_of_card_le hu' ((ha hsa).trans hc.symm).le).symm ▸ hsa)
  have mix (u) (hu : u ∈ A) (v : Finset (Fin n)) (hv : p ∈ v ∧ q ∈ v) : ¬Disjoint u v := by
    obtain hp | hq := h _ hu
    · exact not_disjoint_iff.mpr ⟨p, hp, hv.1⟩
    · exact not_disjoint_iff.mpr ⟨q, hq, hv.2⟩
  refine ⟨S, by rw [show S = insert p s from rfl, card_insert_of_notMem hps, ha hsa], ?_⟩
  intro u hu v hv
  rcases aux u hu with ha | hb <;> rcases aux v hv with hc | hd
  · exact hi ha hc
  · exact mix _ ha _ hd
  · exact fun d => mix _ hc _ hb d.symm
  · exact not_disjoint_iff.mpr ⟨p, hb.1, hd.1⟩


def rankBy (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then i.val else n + i.val

theorem rankBy_injective (S : Finset (Fin n)) : Function.Injective (rankBy S) := by
  intro i j h
  unfold rankBy at h
  split at h <;> split at h <;> apply Fin.ext <;> omega

theorem shiftSimplex (h : S.powersetCard k ⊆ A) (hr : rankBy S p < rankBy S q) :
    S.powersetCard k ⊆ shift p q A := by
  have hne : p ≠ q := fun e => hr.ne (congrArg _ e)
  intro s hs
  refine (mem_shift hne).mpr (.inl ⟨h hs, fun hp hq => h ?_⟩)
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hs
  have hp' : p ∈ S := by
    by_contra hn
    simp only [rankBy, hn, hs hq, ite_false, ite_true] at hr
    omega
  exact mem_powersetCard.mpr ⟨insert_subset hp' ((erase_subset _ _).trans hs), by
    rw [card_insert_of_notMem (by simp [hp]), card_erase_of_mem hq, ← hc]
    have := card_pos.mpr (show s.Nonempty from ⟨q, hq⟩)
    omega⟩

theorem simplexCentre (h : S.powersetCard k ⊆ A) (hs : #S = k+1) :
    noCentre A := by
  intro x
  have hy : k ≤ #(S.erase x) := by
    by_cases hx : x ∈ S
    · rw [card_erase_of_mem hx]; omega
    · rw [erase_eq_of_notMem hx]; omega
  obtain ⟨s, hsub, hc⟩ := exists_subset_card_eq hy
  exact ⟨s, h (mem_powersetCard.mpr ⟨(subset_erase.mp hsub).1, hc⟩), (subset_erase.mp hsub).2⟩

def eligible (k : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  (A : Set (Finset (Fin n))).Sized k ∧ (A : Set (Finset (Fin n))).Intersecting ∧ noCentre A

/-- The Frankl–Füredi reduction, preserving size or enlarging the family. -/
theorem shiftNoCentre (h : eligible k A) :
    ∃ (r : Fin n → ℕ) (F : Finset (Finset (Fin n))), Function.Injective r ∧
      #A ≤ #F ∧ eligible k F ∧ shifted r univ F := by
  by_cases hc : ∃ (G : Finset (Finset (Fin n))) (p q : Fin n),
      #A = #G ∧ eligible k G ∧ twoCover p q G
  · obtain ⟨G, p, q, hc, hg, hpq⟩ := hc
    obtain ⟨F, hf, ⟨hu, hi, htwo, hp, hq⟩, hshift⟩ := tailShift hg.1 hg.2.1 hg.2.2 hpq
    obtain ⟨s, hs, t, ht, hps, hqt, he⟩ := sharedTail hu htwo hp hq hshift
    obtain ⟨S, hS, hI⟩ := completeSimplex hu hi htwo hs ht hps hqt he
    let P := fun L : Finset (Finset (Fin n)) => (L : Set (Finset (Fin n))).Sized k ∧
      (L : Set (Finset (Fin n))).Intersecting ∧ S.powersetCard k ⊆ L
    have hP : P (F ∪ S.powersetCard k) := by
      refine ⟨?_, hI, subset_union_right⟩
      intro u hmem
      exact (mem_union.mp hmem).elim (fun h => hu h) (fun h => (mem_powersetCard.mp h).2)
    have step : ∀ L, P L → ∀ i ∈ univ, ∀ j ∈ univ, rankBy S i < rankBy S j →
        P (shift i j L) := by
      rintro L ⟨h1, h2, h3⟩ i _ j _ hr
      exact ⟨shiftSized i j h1, shiftIntersecting (fun e => hr.ne (congrArg _ e)) h2,
        shiftSimplex h3 hr⟩
    obtain ⟨L, hL, ⟨hl, hl', hsl⟩, hr⟩ := reachShifted _ _ _ hP step
    exact ⟨rankBy S, L, rankBy_injective _, by rw [hc, ← hf, hL]; exact card_le_card subset_union_left, ⟨hl, hl', simplexCentre hsl hS⟩, hr⟩
  · let P := fun L : Finset (Finset (Fin n)) => eligible k L ∧ #A = #L
    have hp : P A := ⟨h, rfl⟩
    have step : ∀ L, P L → ∀ i ∈ univ, ∀ j ∈ univ, i.val < j.val → P (shift i j L) := by
      rintro L ⟨hl, he⟩ i _ j _ hr
      have hne : i ≠ j := fun e => hr.ne (congrArg Fin.val e)
      refine ⟨⟨shiftSized _ _ hl.1, shiftIntersecting hne hl.2.1, ?_⟩,
        he.trans (shiftCard _ _ _).symm⟩
      by_contra hn
      exact hc ⟨L, i, j, he, hl, centreAfterShift hne hl.2.2 hn⟩
    obtain ⟨L, he, hl, hs⟩ := reachShifted Fin.val univ P hp step
    exact ⟨Fin.val, L, Fin.val_injective, he.ge, hl.1, hs⟩

end BooleanFourierAndSunflowers.Family
