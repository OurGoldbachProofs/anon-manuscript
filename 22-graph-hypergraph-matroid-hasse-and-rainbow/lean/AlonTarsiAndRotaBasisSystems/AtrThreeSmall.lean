import AlonTarsiAndRotaBasisSystems.AtrThreeExchange
import AlonTarsiAndRotaBasisSystems.AtrOrderNetwork

/-!
# Exact arrangements through rank three

The three exchange implications only depend on membership of triples in the
basis family. Here we recover the row permutations, and deduce distinctness
of the entries in each column from equality of basis cardinalities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order.Three

variable {X : Type*} {M : Matroid X} {A B C : Set X}
variable {a b c d e f g h i : X}

theorem range_three (x : Fin 3 → X) :
    Set.range x = {x 0, x 1, x 2} := by
  ext z
  rw [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rfl

theorem row {x : Fin 3 → X} (hx : Base M x) :
    Row M (Set.range x) (x 0) (x 1) (x 2) :=
  ⟨⟨by rw [← range_three]; exact hx.2,
    fun h => (by decide : (0 : Fin 3) ≠ 1) (hx.1 h),
    fun h => (by decide : (0 : Fin 3) ≠ 2) (hx.1 h),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (hx.1 h)⟩, (range_three x).symm⟩

theorem reorder {x : Fin 3 → X} (hx : Base M x) (hu : Row M (Set.range x) a b c) :
    ∃ e : Equiv.Perm (Fin 3), x (e 0) = a ∧ x (e 1) = b ∧ x (e 2) = c := by
  have he : Set.range x = Set.range ![a, b, c] := by
    rw [range_three ![a, b, c]]
    exact hu.eq.symm
  obtain ⟨e, he⟩ := enumerate_range hx.1 he
  exact ⟨e, congrFun he.symm 0, congrFun he.symm 1, congrFun he.symm 2⟩

/-- Chan's rank-three conclusion, with occurrences tagged by row and position. -/
theorem rota_three (D : Fin 3 → Fin 3 → X) (hD : ∀ i, Base M (D i)) :
    Rota (Base M) D := by
  by_contra hn
  have h : NoPack M (Set.range (D 0)) (Set.range (D 1)) (Set.range (D 2)) := by
    intro a b c d e f g h i u v w p q r
    obtain ⟨α, h₀, h₁, h₂⟩ := reorder (hD 0) u
    obtain ⟨β, k₀, k₁, k₂⟩ := reorder (hD 1) v
    obtain ⟨γ, l₀, l₁, l₂⟩ := reorder (hD 2) w
    let σ := ![α, β, γ]
    apply hn
    refine ⟨σ, ?_⟩
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨(hD 0).of_range ?_, (hD 0).of_range ?_, (hD 0).of_range ?_⟩
    · rw [range_three]
      change M.IsBase {D 0 (α 0), D 1 (β 0), D 2 (γ 0)}
      rw [h₀, k₀, l₀]
      exact p.base
    · rw [range_three]
      change M.IsBase {D 0 (α 1), D 1 (β 1), D 2 (γ 1)}
      rw [h₁, k₁, l₁]
      exact q.base
    · rw [range_three]
      change M.IsBase {D 0 (α 2), D 1 (β 2), D 2 (γ 2)}
      rw [h₂, k₂, l₂]
      exact r.base
  exact h.pair.single.elim (row (hD 0)) (row (hD 1)) (row (hD 2))

theorem range_two (x : Fin 2 → X) :
    Set.range x = {x 0, x 1} := by
  ext z
  rw [Set.mem_range, Fin.exists_fin_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]

theorem pair_choice (hab : a ≠ b) (u : M.IsBase {a, b}) (v : M.IsBase {c, d}) :
    M.IsBase {a, c} ∨ M.IsBase {a, d} := by
  by_cases h : b ∈ ({c, d} : Set X)
  · rcases (show b = c ∨ b = d from h) with rfl | rfl
    · exact Or.inl u
    · exact Or.inr u
  obtain ⟨t, ⟨ht, _⟩, hbase⟩ := u.exchange v ⟨by simp, h⟩
  rw [Set.insert_sdiff_of_notMem _ (show a ∉ ({b} : Set X) from hab),
    Set.sdiff_self] at hbase
  rw [show insert a (∅ : Set X) = {a} by ext; simp, Set.pair_comm] at hbase
  rcases (show t = c ∨ t = d from ht) with rfl | rfl
  · exact Or.inl hbase
  · exact Or.inr hbase

theorem paired (hab : a ≠ b) (hcd : c ≠ d) (u : M.IsBase {a, b}) (v : M.IsBase {c, d}) :
    (M.IsBase {a, c} ∧ M.IsBase {b, d}) ∨ (M.IsBase {a, d} ∧ M.IsBase {b, c}) := by
  have u' : M.IsBase {b, a} := by rw [Set.pair_comm]; exact u
  have v' : M.IsBase {d, c} := by rw [Set.pair_comm]; exact v
  have hc := pair_choice hcd v u
  have hd := pair_choice hcd.symm v' u
  rw [Set.pair_comm c a, Set.pair_comm c b] at hc
  rw [Set.pair_comm d a, Set.pair_comm d b] at hd
  by_cases h : M.IsBase {a, c}
  · by_cases k : M.IsBase {b, d}
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr ⟨hd.resolve_right k, (pair_choice hab.symm u' v).resolve_right k⟩
  · exact Or.inr ⟨(pair_choice hab u v).resolve_left h, hc.resolve_left h⟩

theorem rota_two (D : Fin 2 → Fin 2 → X) (hD : ∀ i, Base M (D i)) :
    Rota (Base M) D := by
  have hu (i) : M.IsBase {D i 0, D i 1} := by rw [← range_two]; exact (hD i).2
  have hne (i) : D i 0 ≠ D i 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) ((hD i).1 h)
  rcases paired (hne 0) (hne 1) (hu 0) (hu 1) with h | h
  · refine ⟨fun _ => Equiv.refl _, ?_⟩
    rw [Fin.forall_fin_two]
    refine ⟨(hD 0).of_range ?_, (hD 0).of_range ?_⟩ <;> rw [range_two]
    · exact h.1
    · exact h.2
  · refine ⟨![Equiv.refl _, Equiv.swap 0 1], ?_⟩
    rw [Fin.forall_fin_two]
    refine ⟨(hD 0).of_range ?_, (hD 0).of_range ?_⟩ <;> rw [range_two]
    · exact h.1
    · exact h.2

theorem rota_at_most_three {n : ℕ} (hn : n ≤ 3)
    (D : Fin n → Fin n → X) (hD : ∀ i, Base M (D i)) : Rota (Base M) D := by
  match n with
  | 0 => exact ⟨fun _ => Equiv.refl _, fun i => Fin.elim0 i⟩
  | 1 =>
    refine ⟨fun _ => Equiv.refl _, fun j => ?_⟩
    have h : (fun i => D i ((Equiv.refl _) j)) = D j :=
      funext fun i => by rw [Subsingleton.elim i j]; rfl
    rw [h]
    exact hD j
  | 2 => exact rota_two D hD
  | 3 => exact rota_three D hD
  | _ + 4 => exact (Nat.not_succ_le_self 3 (Nat.le_trans (by exact Nat.le_add_left _ _) hn)).elim

end Atr.Order.Three
