import TuzaTriangleTransversal.TttPerturb
import TuzaTriangleTransversal.TttRounding
import TuzaTriangleTransversal.TttIntersections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E : Type} [DecidableEq E] {F H : Family E} {g : Finset E → ℝ}

theorem fractional_sub (p : FractionalPacking F g) (h : H ⊆ F) :
    FractionalPacking H g := by
  refine ⟨fun t ht => p.1 t (h ht),fun e => le_trans ?_ (p.2 e)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun t ht _ => by
    split
    · exact p.1 t ht
    · exact le_rfl)

theorem partial_load (F : Family E) (w : Finset E → ℝ) (t : Finset E) :
    ∑ e ∈ t, load F w e = ∑ s ∈ F, ((t ∩ s).card : ℝ) * w s := by
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_ite_mem t s (fun _ => w s),Finset.sum_const,nsmul_eq_mul]

theorem heavy_triangle (p : FractionalPacking F g) {t : Finset E} (ht : t ∈ F)
    (hc : t.card = 3) (hh : 1 ≤ 2 * g t) :
    (∑ s ∈ F, g s) ≤ (∑ s ∈ rest F t, g s) + 2 := by
  have hb : ∑ e ∈ t, load F g e ≤ 3 := by
    simpa [hc] using Finset.sum_le_card_nsmul t (load F g) 1 (fun e _ => p.2 e)
  rw [partial_load] at hb
  have hs : ∑ s ∈ F, (g s + if s = t then 2 * g t else 0) ≤
      ∑ s ∈ F, ((if Disjoint s t then g s else 0) + ((t ∩ s).card : ℝ) * g s) := by
    apply Finset.sum_le_sum
    intro s h
    by_cases eq : s = t
    · subst s
      simp only [↓reduceIte,Finset.inter_self,hc]
      push_cast
      split <;> linarith [p.1 t ht]
    · simp only [eq,↓reduceIte,add_zero]
      split
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p.1 _ h))
      · rename_i hn
        obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hn
        have hp : (1 : ℝ) ≤ (t ∩ s).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hy,hx⟩⟩
        rw [zero_add]
        exact le_mul_of_one_le_left (p.1 _ h) hp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left ht,
    ← Finset.sum_filter] at hs
  unfold rest
  linarith

theorem incidence_count (F : Family E) (T : Finset E) :
    (∑ e ∈ T, (F.filter (e ∈ ·)).card) = ∑ t ∈ F, (T ∩ t).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.card_filter,Finset.filter_mem_eq_inter]

variable {V : Type} [DecidableEq V] {A : Family (Edge V)}
variable [Fintype V] {w : Finset (Edge V) → ℝ}

theorem cubic_support (hf : Triangles A) (hw : ∀ t ∈ A, 2 * w t < 1)
    (hc : A.card ≤ (tight A w).card) :
    ∀ e ∈ supp A, (A.filter (e ∈ ·)).card = 3 := by
  let deg := fun e : Edge V => (A.filter (e ∈ ·)).card
  let m := fun e => if e ∈ tight A w then 3 else 0
  have hlo : ∀ e, m e ≤ deg e := by
    intro e
    unfold m
    split
    · rename_i he
      have eq := mem_tight.mp he
      rw [load,← Finset.sum_filter] at eq
      have hn : (A.filter (e ∈ ·)).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at eq
        exact zero_ne_one eq
      have hx := Finset.sum_lt_sum_of_nonempty hn (f := fun t => 2 * w t)
        (g := fun _ => (1 : ℝ)) (fun t ht => hw t (Finset.mem_filter.mp ht).1)
      rw [← Finset.mul_sum,eq,Finset.sum_const,nsmul_eq_mul,mul_one,mul_one] at hx
      have h' : 2 < deg e := by exact_mod_cast hx
      omega
    · exact Nat.zero_le _
  have hsum : ∑ e, deg e = A.card * 3 := by
    rw [show ∑ e, deg e = _ from incidence_count A Finset.univ]
    simp only [Finset.univ_inter]
    exact Finset.sum_const_nat (fun t ht => (hf t ht).size)
  have hsum' : ∑ e, m e = (tight A w).card * 3 := by
    unfold m
    rw [Finset.sum_ite_mem _ _ (fun _ => 3),Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  intro e he
  have eq : m e = deg e := by
    by_contra ne
    have := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => hlo x)
      ⟨e,Finset.mem_univ _,lt_of_le_of_ne (hlo e) ne⟩
    omega
  obtain ⟨t,ht,he'⟩ := mem_supp.mp he
  have hd : 0 < deg e := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,he'⟩⟩
  change deg e = 3
  unfold m at eq
  split at eq <;> omega

theorem fractional_mass (hf : Triangles A) (p : FractionalPacking A w) :
    (∑ t ∈ A, w t) ≤ 2 * nu A := by
  classical
  induction A using Finset.strongInductionOn generalizing w with
  | _ A ih =>
    by_contra! bad
    let C := fun T => ∃ g, FractionalPacking A g ∧ 2 * (nu A : ℝ) < ∑ t ∈ A, g t ∧
      tight A g = T
    have ex : (Finset.univ.filter C).Nonempty :=
      ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,p,bad,rfl⟩⟩
    obtain ⟨T,hT,maxT⟩ := Finset.exists_max_image _ Finset.card ex
    obtain ⟨g,pg,hg,rfl⟩ := (Finset.mem_filter.mp hT).2
    have positive : ∀ f, FractionalPacking A f → 2 * (nu A : ℝ) < ∑ t ∈ A, f t →
        ∀ t ∈ A, 0 < f t := by
      intro f pf h t ht
      by_contra! hz
      have hs := Finset.erase_subset t A
      have h' := ih _ (Finset.erase_ssubset ht) (hf.sub hs) (fractional_sub pf hs)
      obtain ⟨P,sp,pp,ep⟩ := maximum (A.erase t)
      have hb : (nu (A.erase t) : ℝ) ≤ nu A := by exact_mod_cast ep ▸ pack_le (sp.trans hs) pp
      linarith [Finset.sum_erase_add A f ht]
    have hc : A.card ≤ (tight A g).card := by
      by_contra! h
      obtain ⟨u,pu,hu,hx⟩ := perturb hf.proper g pg (positive g pg hg) h
      rcases hx with h|⟨t,ht,h⟩
      · exact h.not_ge (maxT _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          u,pu,hg.trans_le hu,rfl⟩))
      · exact (positive u pu (hg.trans_le hu) t ht).ne h.symm
    by_cases heavy : ∃ t ∈ A, 1 ≤ 2 * g t
    · obtain ⟨t,ht,hh⟩ := heavy
      have hs : rest A t ⊂ A := (Finset.ssubset_iff_of_subset (rest_sub ..)).mpr
        ⟨t,ht,fun h => by
          obtain ⟨x,hx⟩ := hf.proper t ht
          exact Finset.disjoint_left.mp (mem_rest.mp h).2 hx hx⟩
      have hr := ih _ hs (hf.sub hs.1) (fractional_sub pg hs.1)
      have hn : (nu (rest A t) : ℝ) + 1 ≤ nu A := by exact_mod_cast delete_le hf.proper ht
      linarith [heavy_triangle pg ht (hf t ht).size hh]
    push Not at heavy
    have reg := cubic_support hf heavy hc
    have hcard : (A.card : ℝ) ≤ 6 * nu A := by exact_mod_cast regular_count hf reg
    have size : (supp A).card = A.card := by
      have h := Finset.sum_card_inter (s := supp A) (B := A) reg
      have hh : ∑ t ∈ A, (supp A ∩ t).card = A.card * 3 := by
        refine Finset.sum_const_nat (fun t ht => ?_)
        rw [Finset.inter_eq_right.mpr (part_supp ht),(hf t ht).size]
      omega
    have total : ∑ e ∈ supp A, load A g e ≤ A.card := by
      simpa [size] using Finset.sum_le_card_nsmul (supp A) (load A g) 1 (fun e _ => pg.2 e)
    rw [partial_load] at total
    have hmass : 3 * (∑ t ∈ A, g t) ≤ (A.card : ℝ) := by
      rw [Finset.mul_sum]
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) total
      intro t ht
      rw [Finset.inter_eq_right.mpr (part_supp ht),(hf t ht).size]
      push_cast
      rfl
    linarith

theorem krivelevich_packing (hf : Triangles A) : tauStar A ≤ 2 * nu A := by
  obtain ⟨g,hg,e⟩ := dual_optimum hf.proper
  exact e ▸ fractional_mass hf hg

theorem krivelevich (G : SimpleGraph V) :
    (tau (graphFamily G) : ℝ) ≤ 2 * nuStar (graphFamily G) ∧
    tauStar (graphFamily G) ≤ 2 * nu (graphFamily G) :=
  ⟨krivelevich_cover (graph_tri G),krivelevich_packing (graph_tri G)⟩

end TuzaTriangleTransversal
