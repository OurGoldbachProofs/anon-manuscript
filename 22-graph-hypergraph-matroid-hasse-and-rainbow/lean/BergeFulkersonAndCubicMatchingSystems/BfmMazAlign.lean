import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import BergeFulkersonAndCubicMatchingSystems.BfmMazGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! At any three-edge boundary where each row meets exactly one
edge, the six rows partition into three labelled pairs. Two such
boundaries can be aligned by a permutation of the matching labels. -/

variable {E D : Type}

def Double (m : Fin 6 → E → ℕ) : Prop := ∀ e, six m e = 2

theorem six_as_sum (m : Fin 6 → E → ℕ) (e : E) : six m e = ∑ i, m i e := by
  simp only [six, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
  change _ = m 0 e + (m 1 e + (m 2 e + (m 3 e + (m 4 e + m 5 e))))
  omega

theorem double_perm {m : Fin 6 → E → ℕ} (h : Double m) (σ : Fin 6 ≃ Fin 6) :
    Double (fun i => m (σ i)) := by
  intro e
  rw [six_as_sum, ← h e, six_as_sum]
  exact Equiv.sum_comp σ (fun i => m i e)

/-- Equal fibre sizes suffice to permute a finite list of labels. -/
theorem align_fibres (f g : Fin 6 → Fin 3)
    (h : ∀ j, Fintype.card {i // f i = j} = Fintype.card {i // g i = j}) :
    ∃ σ : Fin 6 ≃ Fin 6, ∀ i, f i = g (σ i) := by
  let p := fun j => Fintype.equivOfCardEq (h j)
  let σ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨σ, fun i => (p (f i) ⟨i, rfl⟩).property.symm⟩

def mark (x : E → ℕ) (s : E × E × E) : Fin 3 :=
  if x s.1 = 1 then 0 else if x s.2.1 = 1 then 1 else 2

def leg (s : E × E × E) : Fin 3 → E := ![s.1, s.2.1, s.2.2]

theorem mark_exact (x : E → ℕ) (s : E × E × E) (h : degree x s = 1) (j : Fin 3) :
    x (leg s j) = if mark x s = j then 1 else 0 := by
  unfold degree at h
  fin_cases j
  · change x s.1 = if mark x s = 0 then 1 else 0
    unfold mark
    split_ifs <;> first | contradiction | omega
  · change x s.2.1 = if mark x s = 1 then 1 else 0
    unfold mark
    split_ifs <;> first | contradiction | omega
  · change x s.2.2 = if mark x s = 2 then 1 else 0
    unfold mark
    split_ifs <;> first | contradiction | omega

theorem pair_size {m : Fin 6 → E → ℕ} {s : E × E × E}
    (h : Double m) (hs : ∀ i, degree (m i) s = 1) (j : Fin 3) :
    Fintype.card {i // mark (m i) s = j} = 2 := by
  have hh := h (leg s j)
  rw [six_as_sum] at hh
  simp only [fun i => mark_exact (m i) s (hs i) j, Finset.sum_boole, Nat.cast_id] at hh
  rw [Fintype.card_subtype]
  exact hh

theorem align_three {m : Fin 6 → E → ℕ} {n : Fin 6 → D → ℕ}
    {s : E × E × E} {t : D × D × D}
    (hm : Double m) (hn : Double n)
    (hs : ∀ i, degree (m i) s = 1) (ht : ∀ i, degree (n i) t = 1) :
    ∃ σ : Fin 6 ≃ Fin 6, ∀ i j, m i (leg s j) = n (σ i) (leg t j) := by
  obtain ⟨σ, hσ⟩ := align_fibres (fun i => mark (m i) s) (fun i => mark (n i) t)
    (fun j => (pair_size hm hs j).trans (pair_size hn ht j).symm)
  refine ⟨σ, fun i j => ?_⟩
  rw [mark_exact _ _ (hs i), mark_exact _ _ (ht (σ i)), hσ i]



theorem reorder_at {V : Type} (G : Graph V E) (e : E) :
    ∃ b c, ∀ x, PM G x → degree x (e,b,c) = 1 := by
  have he := (G.incident (G.left e) e).mpr (Or.inl rfl)
  have hh : ∀ x, PM G x → degree x (G.star (G.left e)) = 1 := fun _ hx => hx _
  generalize G.star (G.left e) = s at he hh
  rcases s with ⟨a,b,c⟩
  change e = a ∨ e = b ∨ e = c at he
  rcases he with rfl | rfl | rfl
  · exact ⟨b,c,hh⟩
  · refine ⟨a,c,fun x hx => ?_⟩
    have h := hh x hx
    simp only [degree] at h ⊢
    omega
  · refine ⟨a,b,fun x hx => ?_⟩
    have h := hh x hx
    simp only [degree] at h ⊢
    omega

theorem align_one {V W : Type} {G : Graph V E} {H : Graph W D}
    {m : Fin 6 → E → ℕ} {n : Fin 6 → D → ℕ}
    (hm : Double m) (hn : Double n)
    (hs : ∀ i, PM G (m i)) (ht : ∀ i, PM H (n i)) (e : E) (d : D) :
    ∃ σ : Fin 6 ≃ Fin 6, ∀ i, m i e = n (σ i) d := by
  obtain ⟨b,c,hbc⟩ := reorder_at G e
  obtain ⟨p,q,hpq⟩ := reorder_at H d
  obtain ⟨σ,hσ⟩ := align_three hm hn (fun i => hbc _ (hs i)) (fun i => hpq _ (ht i))
  exact ⟨σ, fun i => hσ i 0⟩

end Bfm.Maz
