module

public import SymmetricTableauxAndCodingBounds.CodVolumes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq α]
  {C D : Finset (ι → α)} {d t : ℕ}

lemma Separated.subset (sep : Separated C d) (h : D ⊆ C) : Separated D d :=
  fun x hx y hy => sep x (h hx) y (h hy)

lemma Separated.weaken (sep : Separated C d) (h : t ≤ d) : Separated C t :=
  fun x hx y hy ne => h.trans (sep x hx y hy ne)

lemma separated_one (S : Finset (ι → α)) : Separated S 1 :=
  fun _ _ _ _ ne => hammingDist_pos.mpr ne

lemma separated_insert [DecidableEq ι] (sep : Separated C d) {z : ι → α}
    (h : ∀ x ∈ C, d ≤ hammingDist x z) : Separated (insert z C) d := by
  classical
  intro x hx y hy ne
  rcases mem_insert.mp hx with ex | hxc <;> rcases mem_insert.mp hy with ey | hyc
  · exact (ne (ex.trans ey.symm)).elim
  · rw [ex, hammingDist_comm]; exact h y hyc
  · rw [ey]; exact h x hxc
  · exact sep x hxc y hyc ne

lemma Separated.above_length (sep : Separated C d) (hd : Fintype.card ι < d) : C.card ≤ 1 := by
  exact card_le_one.mpr fun x hx y hy => by
    by_contra h
    exact (hd.not_ge ((sep x hx y hy h).trans hammingDist_le_card_fintype)).elim

def listSize (S : Finset (ι → α)) (z : ι → α) (r : ℕ) : ℕ :=
  (S.filter fun x => hammingDist x z ≤ r).card

lemma packing_local (sep : Separated C d) (ht : 2 * t < d) (z : ι → α) :
    listSize C z t ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx, ex⟩ := mem_filter.mp hx
  obtain ⟨hy, ey⟩ := mem_filter.mp hy
  by_contra h
  have he := (sep x hx y hy h).trans (hammingDist_triangle x z y)
  rw [hammingDist_comm z y] at he
  omega

variable [DecidableEq ι] [Fintype α]

/-- Delete any set of strictly fewer than d coordinates. -/
theorem puncture_bound (sep : Separated C d) (s : Finset ι)
    (hs : Fintype.card ι - s.card < d) : C.card ≤ (Fintype.card α) ^ s.card := by
  let f : C → s → α := fun x i => x.val i.val
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra ne
    have h : (univ.filter fun i => x.val i ≠ y.val i) ⊆ sᶜ := by
      intro i hi
      apply mem_compl.mpr
      intro his
      exact (mem_filter.mp hi).2 (congrFun he (⟨i, his⟩ : s))
    have hc := card_le_card h
    rw [card_compl] at hc
    exact hs.not_ge ((sep x.val x.property y.val y.property ne).trans hc)
  simpa only [Fintype.card_fun, Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem singleton_bound (sep : Separated C d) (h : 1 ≤ d) (hd : d ≤ Fintype.card ι) :
    C.card ≤ (Fintype.card α) ^ (Fintype.card ι - d + 1) := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset ι)) (n := Fintype.card ι - d + 1) (by rw [card_univ]; omega)
  rw [← hs]
  exact puncture_bound sep s (by omega)

variable [Nonempty α]

theorem listSize_sum (S : Finset (ι → α)) (t : ℕ) :
    ∑ z, listSize S z t = S.card * volume (Fintype.card ι) (Fintype.card α) t := by
  have count (s : Finset (ι → α)) (p : (ι → α) → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp
  unfold listSize
  simp_rw [count]
  rw [sum_comm]
  simp_rw [← count]
  change ∑ x ∈ S, (ball x t).card = _
  simp_rw [ball_card]
  rw [sum_const, smul_eq_mul]

theorem sphere_average (S : Finset (ι → α)) (t : ℕ) :
    ∃ z, S.card * volume (Fintype.card ι) (Fintype.card α) t ≤
      Fintype.card α ^ Fintype.card ι * listSize S z t := by
  obtain ⟨z, _, hz⟩ := univ.exists_max_image (fun y => listSize S y t) univ_nonempty
  refine ⟨z, ?_⟩
  rw [← listSize_sum]
  simpa only [card_univ, Fintype.card_fun, smul_eq_mul] using
    sum_le_card_nsmul univ (fun y => listSize S y t) (listSize S z t) hz

theorem hamming_bound (sep : Separated C d) :
    C.card * volume (Fintype.card ι) (Fintype.card α) ((d - 1) / 2) ≤
      Fintype.card α ^ Fintype.card ι := by
  have hs : Separated C (max d 1) := by
    exact fun x hx y hy ne => max_le (sep x hx y hy ne) (hammingDist_pos.mpr ne)
  obtain ⟨z, hz⟩ := sphere_average C ((d - 1) / 2)
  exact hz.trans ((Nat.mul_le_mul_left _ (packing_local hs (by omega) z)).trans
    (by rw [mul_one]))

theorem covering_bound (S : Finset (ι → α)) (t : ℕ)
    (cover : ∀ z, ∃ x ∈ S, hammingDist x z ≤ t) :
    Fintype.card α ^ Fintype.card ι ≤ S.card * volume (Fintype.card ι) (Fintype.card α) t := by
  rw [← listSize_sum, ← Fintype.card_fun, ← card_univ]
  conv_lhs => rw [← Nat.mul_one (#univ), ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro z _
  obtain ⟨x,hx,h⟩ := cover z
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩⟩

theorem gilbert_varshamov (ι α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Nonempty α] (d : ℕ) :
    ∃ S : Finset (ι → α), Separated S d ∧
      Fintype.card α ^ Fintype.card ι ≤
      S.card * volume (Fintype.card ι) (Fintype.card α) (d - 1) := by
  classical
  let good := univ.filter (fun S : Finset (ι → α) => Separated S d)
  have he : (∅ : Finset (ι → α)) ∈ good := mem_filter.mpr ⟨mem_univ _, by simp [Separated]⟩
  obtain ⟨S, hS, hmax⟩ := good.exists_max_image Finset.card ⟨∅, he⟩
  have sep : Separated S d := (mem_filter.mp hS).2
  refine ⟨S, sep, covering_bound S (d - 1) ?_⟩
  intro z
  by_contra! h
  have hn : z ∉ S := fun hz => by simpa using h z hz
  have hi : insert z S ∈ good := mem_filter.mpr ⟨mem_univ _, separated_insert sep
    (fun x hx => by have := h x hx; omega)⟩
  have hm := hmax _ hi
  rw [card_insert_of_notMem hn] at hm
  omega

end SymmetricTableauxAndCodingBounds.Coding
