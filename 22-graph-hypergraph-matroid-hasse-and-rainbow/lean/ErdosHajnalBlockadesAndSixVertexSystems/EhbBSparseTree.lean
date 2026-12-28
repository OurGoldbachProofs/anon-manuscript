import ErdosHajnalBlockadesAndSixVertexSystems.EhbBReverse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- A binary organization of equal-width blocks. At every split, each vertex
of the later half has fewer than p/d neighbors in the entire earlier half. -/
inductive SparseTree (F : SimpleGraph V) (p d : ℕ) : ℕ → Finset V → Prop where
  | leaf {T} (size : T.card = p) : SparseTree F p d 0 T
  | fork {k A B T} (left : SparseTree F p d k A) (right : SparseTree F p d k B)
      (sep : Disjoint A B) (cover : ∀ x, x ∈ T ↔ x ∈ A ∨ x ∈ B)
      (back : ∀ y ∈ B, d * (rowIn F y A).card < p) : SparseTree F p d (k+1) T

theorem tree_card {F : SimpleGraph V} {p d k : ℕ} {T : Finset V}
    (h : SparseTree F p d k T) : T.card = 2^k * p := by
  classical
  induction h with
  | leaf e => simp [e]
  | @fork k A B T _ _ sep cover _ ih ih' =>
    have he : T = A ∪ B := Finset.ext (fun x => (cover x).trans Finset.mem_union.symm)
    rw [he, Finset.card_union_of_disjoint sep, ih, ih', pow_succ]
    ring

theorem tree_combine {F : SimpleGraph V} {p d k : ℕ} {A B S : Finset V}
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (h : ∀ y ∈ B, d * (rowIn F y A).card < p)
    (l : ∃ X ⊆ A, SparseTree F p d k X) (r : ∃ Y ⊆ B, SparseTree F p d k Y) :
    ∃ T ⊆ S, SparseTree F p d (k+1) T := by
  classical
  obtain ⟨X,hx,hX⟩ := l
  obtain ⟨Y,hy,hY⟩ := r
  refine ⟨X ∪ Y,Finset.union_subset (hx.trans ha) (hy.trans hb),
    .fork hX hY (Disjoint.mono hx hy hd) (fun _ => Finset.mem_union) ?_⟩
  intro y h'
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Finset.card_le_card (rowIn_mono F y hx))) (h y (hy h'))

/-- Each level contributes at most one further unit to the scaled average degree. -/
theorem tree_links {F : SimpleGraph V} {p d k : ℕ} {T : Finset V}
    (h : SparseTree F p d k T) : d * links F T T ≤ (d+k) * T.card * p := by
  classical
  induction h with
  | @leaf T e =>
    have h₁ := Nat.mul_le_mul_left d (links_trivial F T T)
    simpa only [e, Nat.add_zero,mul_assoc] using h₁
  | @fork k A B T l r sep cover back ih ih' =>
    have he : T = A ∪ B := Finset.ext (fun x => (cover x).trans Finset.mem_union.symm)
    have h₁ : d * links F B A ≤ B.card * p := links_upper (fun x hx => (back x hx).le)
    have h₂ : A.card = B.card := (tree_card l).trans (tree_card r).symm
    rw [he, links_square F sep, Finset.card_union_of_disjoint sep]
    calc
      _ = d * links F A A + d * links F B B + 2 * (d * links F B A) := by ring
      _ ≤ (d+k)*A.card*p + (d+k)*B.card*p + 2*(B.card*p) :=
        Nat.add_le_add (Nat.add_le_add ih ih') (Nat.mul_le_mul_left _ h₁)
      _ = _ := by rw [h₂]; ring

theorem tree_low_degree {F : SimpleGraph V} {p d k : ℕ} {T : Finset V}
    (h : SparseTree F p d k T) (hp : 0 < p) (hd : 0 < d) (hk : k ≤ d) :
    ∃ U ⊆ T, T.card ≤ 2 * U.card ∧ ∀ x ∈ U, (rowIn F x U).card < 4*p := by
  have hb : 2 * (1 * links F T T) ≤ T.card * (4*p) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = 2 * (d * links F T T) := by ring
      _ ≤ 2 * ((d+k)*T.card*p) := Nat.mul_le_mul_left _ (tree_links h)
      _ ≤ 2 * ((d+d)*T.card*p) := by gcongr
      _ = _ := by ring
  obtain ⟨W,hw,hw',hr⟩ := trim_links (by omega : 0 < 4*p) hb
  refine ⟨W,hw,by omega,?_⟩
  intro x hx
  have h' := hr x hx
  rw [one_mul] at h'
  exact (Finset.card_le_card (rowIn_mono F x hw)).trans_lt h'

end Ehb
