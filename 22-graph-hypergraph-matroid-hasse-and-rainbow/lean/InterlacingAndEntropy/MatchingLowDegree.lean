module
public import InterlacingAndEntropy.MatchingForest
public import InterlacingAndEntropy.MatchingSmallGraphs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Finset Polynomial
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A S B : Finset V} {v : V}

variable {R : Type} [CommRing R]

theorem isolated_value (h : ∀ u ∈ S, (nbr G S u).card = 0) (x : R) :
    value G S x = x^S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp
    have hn : nbr G S v = ∅ := Finset.card_eq_zero.mp (h v hv)
    have ht : ∀ u ∈ S.erase v, (nbr G (S.erase v) u).card = 0 := by
      intro u hu
      exact Nat.eq_zero_of_le_zero
        ((degree_mono G (erase_subset _ _) u).trans_eq (h u (mem_of_mem_erase hu)))
    rw [deletion G hv,hn,sum_empty,sub_zero,ih _ (erase_ssubset hv) ht,
      ← card_erase_add_one hv,pow_succ']

theorem singleton_value (G : SimpleGraph V) (v : V) (x : R) :
    value G {v} x = x := by
  have hn : nbr G {v} v = ∅ := by
    ext u
    simp [mem_nbr]
    intro he
    simp [he]
  rw [deletion G (mem_singleton_self v),hn,sum_empty,sub_zero,erase_singleton,
    value_empty,mul_one]

theorem pair_value {u : V} (h : G.Adj v u) (x : R) : value G {v,u} x = x^2-1 := by
  have hn : nbr G {v,u} v = {u} := by
    ext a
    rw [mem_nbr]
    simp only [mem_insert,mem_singleton]
    exact ⟨fun ⟨e,he⟩ => e.resolve_left he.ne.symm, by rintro rfl; exact ⟨Or.inr rfl,h⟩⟩
  rw [deletion G (mem_insert_self ..),hn,sum_singleton,erase_insert (by simpa using h.ne),
    singleton_value G u,erase_singleton,value_empty,sq]

theorem sparse_shape (hd : ∀ u ∈ S, (nbr G S u).card ≤ 1) :
    ∃ a b : ℕ, S.card = a + 2*b ∧ ∀ x : R, value G S x = x^a * (x^2-1)^b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : ∀ v ∈ S, (nbr G S v).card = 0
    · exact ⟨S.card,0,by simp,by intro x; simp [isolated_value he]⟩
    push Not at he
    obtain ⟨v,hv,hn⟩ := he
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hs,ha⟩ := (mem_nbr G).mp hu
    have hp : ClosedPart G {v,u} S := by
      refine ⟨insert_subset hv (singleton_subset_iff.mpr hs),?_⟩
      intro a h b hb e
      simp only [mem_insert,mem_singleton] at h ⊢
      have hne := (mem_nbr G).mpr ⟨hb,e⟩
      rcases h with rfl|rfl
      · exact Or.inr (card_le_one.mp (hd _ hv) _ hne _ hu)
      exact Or.inl (card_le_one.mp (hd _ hs) _ hne _ ((mem_nbr G).mpr ⟨hv,ha.symm⟩))
    have hsub : S \ {v,u} ⊂ S :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨v,hv,by simp⟩
    obtain ⟨a,b,hc,he'⟩ := ih _ hsub
      (fun i hi => (degree_mono G hsub.1 i).trans (hd i (hsub.1 hi)))
    refine ⟨a,b+1,?_,?_⟩
    · have h := card_sdiff_add_card_eq_card hp.1
      rw [hc,card_pair ha.ne] at h
      omega
    · intro x
      rw [hp.factor x,pair_value ha,he',pow_succ]
      ring

theorem sparse_roots (hd : ∀ u ∈ S, (nbr G S u).card ≤ 1)
    {z : ℂ} (h : (poly G S).IsRoot z) : z = 0 ∨ z = 1 ∨ z = -1 := by
  obtain ⟨a,b,_,he⟩ := sparse_shape (R := ℂ) hd
  rw [IsRoot.def,eval_poly,he] at h
  rcases mul_eq_zero.mp h with h'|h'
  · exact Or.inl (eq_zero_of_pow_eq_zero h')
  · exact Or.inr (sq_eq_one_iff.mp (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h')))

abbrev edgeGraph : SimpleGraph (Fin 2) := ⊤

theorem one_edge (x : R) : value edgeGraph univ x = x^2-1 := by
  rw [show (univ : Finset (Fin 2)) = {0,1} by decide]
  exact pair_value (by decide : edgeGraph.Adj 0 1) x

theorem degree_one_exception :
    edgeGraph.maxDegree = 1 ∧ (poly edgeGraph univ).IsRoot (1 : ℂ) ∧
      2 * Real.sqrt ((edgeGraph.maxDegree : ℝ)-1) < ‖(1 : ℂ)‖ := by
  have hd : edgeGraph.maxDegree = 1 := by decide
  refine ⟨hd,?_,?_⟩
  · rw [IsRoot.def,eval_poly,one_edge]
    norm_num
  · norm_num [hd]

/-- A single edge and an isolated starting vertex. -/
def splitGraph : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j => i = 0 ∧ j = 1

instance splitGraphDec : DecidableRel splitGraph.Adj := by
  unfold splitGraph
  infer_instance

theorem isolated_start : ¬ (poly (R := ℂ) splitGraph univ ∣
    (treeValues X (walks splitGraph univ 2 (mem_univ _))).1) := by
  have hn : nbr splitGraph univ 2 = ∅ := by rw [filter_nbr]; decide
  have ht : (treeValues (X : ℂ[X]) (walks splitGraph univ 2 (mem_univ _))).1 = X := by
    have h := walk_step splitGraph (mem_univ 2) (X : ℂ[X])
    rw [branch,dite_eq_left (mem_univ _),hn] at h
    simp [h]
  have hg : poly (R := ℂ) splitGraph univ = X * (X^2-1) := by
    rw [poly_deletion splitGraph (mem_univ 2),hn,sum_empty,sub_zero,poly,
      show (univ : Finset (Fin 3)).erase 2 = {0,1} by decide]
    rw [pair_value (by decide : splitGraph.Adj 0 1)]
  rw [ht,hg]
  rintro ⟨p,hp⟩
  have he := congrArg (Polynomial.eval (1:ℂ)) hp
  simp at he

end InterlacingAndEntropy.Matching
