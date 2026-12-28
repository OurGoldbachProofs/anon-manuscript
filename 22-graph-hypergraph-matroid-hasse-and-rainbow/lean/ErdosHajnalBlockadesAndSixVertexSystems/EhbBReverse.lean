import ErdosHajnalBlockadesAndSixVertexSystems.EhbBIncidence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Repair the direction of a sparse pair while forcing equal shore sizes. -/
theorem reverse_sparse {F : SimpleGraph V} {A B : Finset V} {p C d r : ℕ}
    (hp : 0 < p) (hs : SparseRows F A B r) (ha : A.card = C * p)
    (hb : r * A.card ≤ B.card) (hr : 4 ≤ r) (hd : 2*d*C ≤ r) :
    ∃ Y ⊆ B, Y.card = A.card ∧ Disjoint A Y ∧ ∀ y ∈ Y, d * (rowIn F y A).card < p := by
  classical
  have h : 2 * (d * links F B A) ≤ B.card * p := by
    rw [links_swap]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    calc
      _ = 2*d * (r * links F A B) := by ring
      _ ≤ 2*d * (A.card * B.card) := Nat.mul_le_mul_left _ (links_upper (fun x hx => (hs x hx).le))
      _ = 2*d*C * (B.card * p) := by rw [ha]; ring
      _ ≤ r * (B.card * p) := Nat.mul_le_mul_right _ hd
  obtain ⟨T,ht,hn,hd'⟩ := trim_links hp h
  have hn' : A.card ≤ (T \ A).card := by
    have h₁ := Finset.card_le_card_sdiff_add_card (s := T) (t := A)
    have h₂ := (Nat.mul_le_mul_right A.card hr).trans hb
    omega
  obtain ⟨Y,hy,hY⟩ := Finset.exists_subset_card_eq hn'
  refine ⟨Y,hy.trans (Finset.sdiff_subset.trans ht),hY,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hx hx' => (Finset.mem_sdiff.mp (hy hx')).2 hx
  · exact fun _ hx => hd' _ (Finset.mem_sdiff.mp (hy hx)).1

/-- One split loses a factor depending only on the requested degree cutoff
and the scale factor of the remaining recursion. -/
def splitCost (h d C : ℕ) : ℕ :=
  (4 + h + 2*d*C)^h * C

theorem splitCost_pos (h d : ℕ) {C : ℕ} (hc : 0 < C) : 0 < splitCost h d C :=
  Nat.mul_pos (Nat.pow_pos (by omega)) hc

theorem split_rows [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {S : Finset V} {p C d : ℕ} (hp : 0 < p) (hc : 0 < C)
    (hs : splitCost (Fintype.card U) d C * p ≤ S.card) :
    ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ A ⊆ S, ∃ B ⊆ S,
      A.card = C * p ∧ B.card = C * p ∧ Disjoint A B ∧
        ∀ y ∈ B, d * (rowIn F y A).card < p := by
  rw [splitCost, mul_assoc] at hs
  obtain ⟨F,hF,X,hx,Y,hy,hX,hY,sp⟩ := sparse_rows_of_free hf (by omega) (Nat.mul_pos hc hp) hs
  obtain ⟨A,ha,hA⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨B,hb,hB,hd,ht⟩ := reverse_sparse hp
    (F := F) (d := d) (A := A) (B := Y) (r := 4 + Fintype.card U + 2*d*C)
    (fun _ h => sp _ (ha h)) hA (by rwa [hA]) (by omega) (by omega)
  exact ⟨F,hF,A,ha.trans hx,B,hb.trans hy,hA,hB.trans hA,hd,ht⟩

end Ehb
