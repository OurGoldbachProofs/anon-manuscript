import TuzaTriangleTransversal.TttClasses
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] [Fintype V]
variable {A : Type} [AddCommMonoid A] [IsCancelAdd A]

def Level (f : V → A) (c : A) (t : Finset (Edge V)) : Prop :=
  ∃ x y z, t = face x y z ∧ f x + f y + f z = c

omit [Fintype V] [IsCancelAdd A] in
theorem level_orient {f : V → A} {c : A} {t : Finset (Edge V)}
    (h : Level f c t) {a b : V} (he : s(a,b) ∈ t) :
    ∃ z, t = face a b z ∧ f a + f b + f z = c := by
  obtain ⟨x,y,z,rfl,hc⟩ := h
  simp only [mem_face,Sym2.eq_iff] at he
  rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨z,rfl,hc⟩
  · exact ⟨z,(face_swap ..).symm,by rw [← hc]; ac_rfl⟩
  · exact ⟨y,by rw [face_swap b a y,face_rotate b a y],by rw [← hc]; ac_rfl⟩
  · exact ⟨y,face_rotate ..,by rw [← hc]; ac_rfl⟩
  · exact ⟨x,(face_rotate ..).symm,by rw [← hc]; ac_rfl⟩
  · exact ⟨x,by rw [face_swap b a x,face_rotate x b a],by rw [← hc]; ac_rfl⟩

omit [Fintype V] in
theorem level_packing {f : V → A} (hf : Function.Injective f) (c : A)
    (F : Family (Edge V)) (h : ∀ t ∈ F, Level f c t) : Packs F := by
  intro t ht u hu ne
  change Disjoint t u
  rw [Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨z,et,ez⟩ := level_orient (h t ht) he
    obtain ⟨w,eu,ew⟩ := level_orient (h u hu) he'
    have hw := hf (add_left_cancel (ez.trans ew.symm))
    exact ne (by rw [et,eu,hw])

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def ends (e : Edge V) := ∑ x : V, if x ∈ e then G.degree x else 0

theorem ends_sum : ∑ e ∈ G.edgeFinset, ends G e = ∑ x : V, G.degree x ^ 2 := by
  unfold ends
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter,← G.incidenceFinset_eq_filter,Finset.sum_const,
    G.card_incidenceFinset_eq_degree,smul_eq_mul,pow_two]

theorem ends_pair (x y : V) (h : x ≠ y) :
    ends G s(x,y) = G.degree x + G.degree y := by
  unfold ends
  have h' : ∀ z : V, z ∈ s(x,y) ↔ z ∈ ({x,y} : Finset V) := by simp [Sym2.mem_iff]
  simp_rw [h']
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_pair h]

theorem sum_levels [Fintype A] (f : V ≃ A) :
    (∑ x, G.degree x ^ 2) ≤ G.edgeFinset.card * Fintype.card V +
      Fintype.card V * (3 * nu (graphFamily G)) := by
  classical
  let P := fun c => (graphFamily G).filter (Level f c)
  have sp : ∀ c, P c ⊆ graphFamily G := fun _ => Finset.filter_subset ..
  have bound : ∀ c, (supp (P c)).card ≤ 3 * nu (graphFamily G) := by
    intro c
    have pp := level_packing f.injective c (P c) (fun t ht => (Finset.mem_filter.mp ht).2)
    rw [((graph_tri G).sub (sp c)).total pp]
    exact Nat.mul_le_mul_left _ (pack_le (sp c) pp)
  have point : ∀ e ∈ G.edgeFinset, ends G e ≤
      Fintype.card V + ∑ c, if e ∈ supp (P c) then 1 else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      let U := G.neighborFinset x
      let W := G.neighborFinset y
      have hi : (U ∩ W).card ≤ (Finset.univ.filter (fun c => s(x,y) ∈ supp (P c))).card := by
        apply Finset.card_le_card_of_injOn (fun z => f x + f y + f z)
        · intro z hz
          obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hz
          have ht : face x y z ∈ graphFamily G := mem_graphFamily.mpr ⟨x,y,z,hxy,
            (G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hy,rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_supp.mpr
            ⟨_,Finset.mem_filter.mpr ⟨ht,x,y,z,rfl,rfl⟩,by simp [face]⟩⟩
        · exact fun _ _ _ _ h => f.injective (add_left_cancel h)
      rw [Finset.card_filter] at hi
      have hs := Finset.card_union_add_card_inter U W
      have hu := Finset.card_le_univ (U ∪ W)
      rw [ends_pair G x y hxy.ne,← G.card_neighborFinset_eq_degree,
        ← G.card_neighborFinset_eq_degree]
      exact hs.ge.trans (Nat.add_le_add hu hi)
  rw [← ends_sum]
  refine (Finset.sum_le_sum point).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_comm,
    Fintype.card_congr f]
  apply Nat.add_le_add_left
  have hb : ∀ c : A, ∑ e ∈ G.edgeFinset, (if e ∈ supp (P c) then 1 else 0) ≤
      3 * nu (graphFamily G) := by
    intro c
    rw [← Finset.card_filter,Finset.filter_mem_eq_inter]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (bound c)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => hb c)

theorem density (h : 7 * Fintype.card V ^ 2 ≤ 16 * G.edgeFinset.card) :
    tau (graphFamily G) ≤ 2 * nu (graphFamily G) := by
  have hs : supp (graphFamily G) ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨t,ht,hx⟩ := mem_supp.mp he
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := mem_graphFamily.mp ht
    exact (show face a b c ⊆ G.edgeFinset by simp [face,Finset.insert_subset_iff,ha,hb,hc]) hx
  have ht := cut (graph_tri G) _ hs
  by_cases hn : Fintype.card V = 0
  · have := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    rw [hn] at this
    change G.edgeFinset.card ≤ 0 at this
    omega
  have : NeZero (Fintype.card V) := ⟨hn⟩
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : V => G.degree x)
  rw [Finset.card_univ,G.sum_degrees_eq_twice_card_edges] at hc
  have hb := hc.trans (Nat.mul_le_mul_left _ (sum_levels G (Fintype.equivFin V)))
  have h₁ := Nat.mul_le_mul_left G.edgeFinset.card h
  have h₂ : Fintype.card V ^ 2 * G.edgeFinset.card ≤
      Fintype.card V ^ 2 * (4 * nu (graphFamily G)) := by nlinarith only [h₁,hb]
  have := Nat.le_of_mul_le_mul_left h₂ (pow_pos (Nat.pos_of_ne_zero hn) 2)
  omega

end TuzaTriangleTransversal
