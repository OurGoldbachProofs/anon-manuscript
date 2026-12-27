import TuzaTriangleTransversal.TttDuality
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E : Type} [DecidableEq E] {F : Family E}

theorem load_nonneg {d : Finset E → ℝ} (hn : ∀ t ∈ F, 0 ≤ d t) (e : E) :
    0 ≤ load F d e := Finset.sum_nonneg fun _ ht => by
  split
  · exact hn _ ht
  · exact le_rfl

theorem entry_le_load {d : Finset E → ℝ} (hn : ∀ t ∈ F, 0 ≤ d t)
    {t : Finset E} (ht : t ∈ F) {e : E} (he : e ∈ t) :
    d t ≤ load F d e := by
  have h := Finset.single_le_sum (f := fun s => if e ∈ s then d s else 0)
    (s := F) (fun s hs => by split; exact hn _ hs; exact le_rfl) ht
  simpa only [load,he,↓reduceIte] using h

theorem load_step (F : Family E) (g d : Finset E → ℝ) (r : ℝ) (e : E) :
    load F (fun t => g t + r * d t) e = load F g e + r * load F d e := by
  simp only [load,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp

theorem direction (T : Finset E) (hc : T.card < F.card) :
    ∃ d : Finset E → ℝ, (∀ e ∈ T, load F d e = 0) ∧
      (∃ t ∈ F, d t ≠ 0) ∧ 0 ≤ ∑ t ∈ F, d t := by
  classical
  let v : ↥F → ↥T → ℝ := fun t e => if e.val ∈ t.val then 1 else 0
  have hn : ¬ LinearIndependent ℝ v := by
    intro h
    have hr := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at hr
    omega
  obtain ⟨w,hw,t,ht⟩ := Fintype.not_linearIndependent_iff.mp hn
  let d := fun t => if h : t ∈ F then w ⟨t,h⟩ else 0
  have nd : d t ≠ 0 := by simpa [d,t.property] using ht
  have hd : ∀ e ∈ T, load F d e = 0 := by
    intro e he
    have q := congrFun hw ⟨e,he⟩
    rw [Finset.sum_apply] at q
    rw [load,Finset.sum_subtype F (p := (· ∈ F)) (fun _ => Iff.rfl)]
    have eq : ∀ i : ↥F, d i = w i := fun i => by simp [d,i.property]
    simp only [Pi.smul_apply,smul_eq_mul,v,mul_ite,mul_one,mul_zero,Pi.zero_apply] at q
    simp only [eq]
    exact q
  by_cases h : 0 ≤ ∑ i ∈ F, d i
  · exact ⟨d,hd,⟨t,t.property,nd⟩,h⟩
  · refine ⟨fun i => -d i,?_,⟨t,t.property,neg_ne_zero.mpr nd⟩,?_⟩
    · intro e he
      rw [show load F (fun i => -d i) e = -load F d e from ?_,hd e he,neg_zero]
      simp only [load,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp
    · rw [Finset.sum_neg_distrib]
      linarith

variable [Fintype E]

noncomputable def tight (F : Family E) (g : Finset E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => load F g e = 1)

theorem mem_tight {g : Finset E → ℝ} {e : E} :
    e ∈ tight F g ↔ load F g e = 1 := by
  classical
  simp [tight]

theorem perturb (hf : Proper F) (g : Finset E → ℝ) (pg : FractionalPacking F g)
    (hg : ∀ t ∈ F, 0 < g t) (hc : (tight F g).card < F.card) :
    ∃ w, FractionalPacking F w ∧ (∑ t ∈ F, g t) ≤ ∑ t ∈ F, w t ∧
      ((tight F g).card < (tight F w).card ∨ ∃ t ∈ F, w t = 0) := by
  classical
  obtain ⟨d,hd,⟨t,ht,dt⟩,hs⟩ := direction _ hc
  let D := F.filter (fun t => d t < 0)
  let U := Finset.univ.filter (fun e => 0 < load F d e)
  let a := fun s => g s / (-d s)
  let b := fun e => (1 - load F g e) / load F d e
  let R := D.image a ∪ U.image b
  have mem : ∀ x, x ∈ R ↔ (∃ s ∈ D, a s = x) ∨ (∃ e ∈ U, b e = x) :=
    fun x => by rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
  have hr : R.Nonempty := by
    by_cases h : D.Nonempty
    · obtain ⟨s,hss⟩ := h
      exact ⟨_,(mem _).mpr (.inl ⟨_,hss,rfl⟩)⟩
    have nh : ∀ s ∈ F, 0 ≤ d s := fun s hss => le_of_not_gt fun hh =>
      h ⟨s,Finset.mem_filter.mpr ⟨hss,hh⟩⟩
    obtain ⟨e,he⟩ := hf t ht
    have he' : 0 < load F d e := lt_of_lt_of_le (lt_of_le_of_ne (nh t ht) dt.symm)
      (entry_le_load nh ht he)
    exact ⟨_,(mem _).mpr (.inr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩,rfl⟩)⟩
  obtain ⟨r,hr',hmin⟩ := Finset.exists_min_image R id hr
  have hrp : 0 < r := by
    rcases (mem _).mp hr' with ⟨s,hss,rfl⟩|⟨e,he,rfl⟩
    · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hss
      exact div_pos (hg s h₁) (neg_pos.mpr h₂)
    · have hp := (Finset.mem_filter.mp he).2
      have hh : load F g e ≠ 1 := fun h => hp.ne' (hd e (mem_tight.mpr h))
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (pg.2 e) hh)) hp
  let w := fun s => g s + r * d s
  refine ⟨w,⟨?_,?_⟩,?_,?_⟩
  · intro s hss
    by_cases h : d s < 0
    · have ha : r ≤ a s := hmin (a s) ((mem _).mpr
        (.inl ⟨s,Finset.mem_filter.mpr ⟨hss,h⟩,rfl⟩))
      have hb := (le_div_iff₀ (neg_pos.mpr h)).mp ha
      unfold w
      linarith
    · exact add_nonneg (pg.1 _ hss) (mul_nonneg hrp.le (le_of_not_gt h))
  · intro e
    rw [load_step]
    by_cases h : 0 < load F d e
    · have hb : r ≤ b e := hmin (b e) ((mem _).mpr
        (.inr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))
      exact (le_sub_iff_add_le'.mp ((le_div_iff₀ h).mp hb))
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hrp.le
        (le_of_not_gt h))).trans (pg.2 e)
  · unfold w
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg hrp.le hs)
  · rcases (mem _).mp hr' with ⟨s,hss,hsr⟩|⟨e,he,her⟩
    · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hss
      refine .inr ⟨s,h₁,?_⟩
      have := (div_eq_iff (neg_ne_zero.mpr h₂.ne)).mp hsr
      unfold w
      linarith
    · left
      apply Finset.card_lt_card
      have hsub : tight F g ⊆ tight F w := by
        intro x hx
        rw [mem_tight,load_step,hd x hx,mem_tight.mp hx,mul_zero,add_zero]
      refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨e,?_,fun h =>
        (Finset.mem_filter.mp he).2.ne' (hd e h)⟩
      rw [mem_tight,load_step]
      have := (div_eq_iff (Finset.mem_filter.mp he).2.ne').mp her
      linarith

end TuzaTriangleTransversal
