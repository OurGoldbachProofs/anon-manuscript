import ErdosHajnalBlockadesAndSixVertexSystems.EhbBMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- The alternatives used at a nonempty set by the power-law induction.
The degree budget is for a closed neighborhood. The blockade may have
unequal widths and the choice of color is local to each induction step. -/
def PolynomialSplit (G : SimpleGraph V) (b : ℕ) (S : Finset V) : Prop :=
  (∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ T ⊆ S, ∃ d m : ℕ,
    0 < d ∧ d*m ≤ T.card ∧ S.card ≤ m^b ∧ ∀ x ∈ T, (rowIn F x T).card < d) ∨
  (∃ L : List (Finset V), 2 ≤ L.length ∧
    (∀ A ∈ L, A ⊂ S ∧ S.card ≤ L.length^b * A.card) ∧
    (L.Pairwise (FullCross G) ∨ L.Pairwise (FullCross Gᶜ)))

theorem product_weaken {G : SimpleGraph V} {S : Finset V} {m n : ℕ}
    (h : ProductAtLeast G S n) (hm : m ≤ n) : ProductAtLeast G S m := by
  obtain ⟨X,hx,Y,hy,c,s,e⟩ := h
  exact ⟨X,hx,Y,hy,c,s,hm.trans e⟩

/-- The induction transfers a factor of k across k blocks. Taking the
minimum required integer product avoids rounding issues. -/
theorem split_product {G : SimpleGraph V} {b : ℕ}
    (h : ∀ S : Finset V, S.Nonempty → PolynomialSplit G b S)
    (S : Finset V) : ∃ m, S.card ≤ m^b ∧ ProductAtLeast G S m := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|hs
    · refine ⟨0,by simp [e],∅,Finset.empty_subset _,∅,Finset.empty_subset _,?_⟩
      simp [SimpleGraph.IsClique]
    rcases h S hs with ⟨F,hF,T,ht,d,m,hd,hn,hm,hr⟩|⟨L,hl,hL,cross⟩
    · have step := product_by_degree ht hd hr hn hs
      rcases hF with rfl|rfl
      · exact ⟨m,hm,step⟩
      · exact ⟨m,hm,product_compl.mp step⟩
    have ht : ∀ A ∈ L, ∃ m, S.card ≤ (L.length*m)^b ∧ ProductAtLeast G A m := by
      intro A ha
      obtain ⟨m,hm,hm'⟩ := ih A (hL A ha).1
      exact ⟨m,by rw [mul_pow]; exact (hL A ha).2.trans (Nat.mul_le_mul_left _ hm),hm'⟩
    have ex : ∃ m, S.card ≤ (L.length*m)^b := by
      have hn : L ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨m,hm,_⟩ := ht _ (List.head_mem hn)
      exact ⟨m,hm⟩
    refine ⟨L.length*Nat.find ex,Nat.find_spec ex,
      product_pure_list (fun _ ha => (hL _ ha).1.1) ?_ cross⟩
    intro A ha
    obtain ⟨m,hm,hm'⟩ := ht A ha
    exact product_weaken hm' (Nat.find_min' ex hm)

/-- Finite-order conversion of the degree-or-blockade dichotomy into a
power-law homogeneous set, including the empty host. -/
theorem split_homogeneous [Fintype V] {G : SimpleGraph V} {b : ℕ} (hb : 0 < b)
    (h : ∀ S : Finset V, S.Nonempty → PolynomialSplit G b S) :
    ∃ A : Finset V, Homogeneous G A ∧
      (Fintype.card V : ℝ) ^ ((2*b : ℕ) : ℝ)⁻¹ ≤ A.card := by
  obtain ⟨m,hm,hp⟩ := split_product h Finset.univ
  rw [Finset.card_univ] at hm
  obtain ⟨A,ha,ca⟩ := homNum_attained G
  refine ⟨A,ha,?_⟩
  rw [ca,reciprocal_iff_order (by omega : 0 < 2*b),pow_mul]
  exact hm.trans (Nat.pow_le_pow_left (product_to_hom hp) _)

end Ehb
