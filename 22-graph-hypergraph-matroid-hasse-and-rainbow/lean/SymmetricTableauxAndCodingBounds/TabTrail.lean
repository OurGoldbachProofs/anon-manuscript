module
public import SymmetricTableauxAndCodingBounds.TabShadow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {A F : ℕ → ℕ → ℕ} {i j k x y m n : ℕ}

/-- If two descending points are chosen, their rectangle contains a
bumped point. The top and left edges are excluded. -/
lemma Layer.shadow_between (h : Layer A F) (s : Sparse A) (hi : i < j) (hy : y < x)
    (ha : 0 < A i x) (hb : 0 < A j y) :
    ∃ p q, i < p ∧ p ≤ j ∧ y < q ∧ q ≤ x ∧ 0 < shadow F p q := by
  by_contra hn
  have hr : Rise F j x := by
    clear hb
    induction j, hi using Nat.le_induction with
    | base => exact (h.rise_iff s _ _).mpr (Or.inl ha)
    | succ j hij ih =>
      have r : Rise F j x := ih (by
        intro hnone
        obtain ⟨p,q,hp,hpj,hq,hqx,hh⟩ := hnone
        exact hn ⟨p,q,hp,by omega,hq,hqx,hh⟩)
      exact (h.rise_iff s _ _).mpr (Or.inr ⟨r,fun d =>
        hn ⟨j,x,hij,by omega,hy,le_rfl,shadow_pos.mpr ⟨r,d⟩⟩⟩)
  have hd : Drop F j x := by
    clear ha hr
    induction x, hy using Nat.le_induction with
    | base => exact (h.drop_iff s _ _).mpr (Or.inl hb)
    | succ x hyx ih =>
      have d : Drop F j x := ih (by
        intro hnone
        obtain ⟨p,q,hp,hpj,hq,hqx,hh⟩ := hnone
        exact hn ⟨p,q,hp,hpj,hq,by omega,hh⟩)
      exact (h.drop_iff s _ _).mpr (Or.inr ⟨d,fun r =>
        hn ⟨j,x,hi,le_rfl,hyx,by omega,shadow_pos.mpr ⟨r,d⟩⟩⟩)
  exact hn ⟨j,x,hi,le_rfl,hy,le_rfl,shadow_pos.mpr ⟨hr,hd⟩⟩

/-- In the reverse direction one can choose an original letter after
any earlier index strictly preceding the first bump. -/
lemma Layer.source_between (h : Layer A F) (s : Sparse A) (hi : i < j) (hy : y < x)
    (ha : 0 < shadow F i x) (hb : 0 < shadow F j y) :
    ∃ p q, i ≤ p ∧ p < j ∧ y ≤ q ∧ q < x ∧ 0 < A p q := by
  obtain ⟨k,hk,hb'⟩ := h.rise_source (shadow_pos.mp hb).1
  obtain ⟨z,hz,ha'⟩ := h.drop_source (shadow_pos.mp ha).2
  by_cases hki : i ≤ k
  · exact ⟨k,y,hki,hk,le_rfl,hy,hb'⟩
  by_cases hzy : y ≤ z
  · exact ⟨i,z,le_rfl,hi,hzy,hz,ha'⟩
  have u := (h.rise_back s hb' (shadow_pos.mp hb).1 (lt_of_not_ge hki) hi.le).1
  have v := (h.drop_back s ha' (shadow_pos.mp ha).2 (lt_of_not_ge hzy) hy.le).2 hy
  exact (v u).elim

/-- A trail of k+1 points ending in the given cell. The horizontal
coordinate relation distinguishes ascending and descending trails. -/
noncomputable def Trail (r : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, i, x => 0 < A i x
  | k+1, i, x => 0 < A i x ∧ ∃ j y, j < i ∧ r y x ∧ Trail r A k j y

def HasTrail (r : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ i x, Trail r A k i x

lemma trail_end {r : ℕ → ℕ → Prop} (t : Trail r A k i x) : 0 < A i x := by
  cases k with
  | zero => exact t
  | succ _ => exact t.1

lemma Layer.project (h : Layer A F) (s : Sparse A)
    (t : Trail (· > ·) A (k+1) i x) :
    ∃ j y, j ≤ i ∧ x < y ∧ Trail (· > ·) (shadow F) k j y := by
  induction k generalizing i x with
  | zero =>
    obtain ⟨ha,p,q,hp,hq,ht⟩ := t
    obtain ⟨j,y,_,hj,hy,_,hh⟩ := h.shadow_between s hp hq ht ha
    exact ⟨j,y,hj,hy,hh⟩
  | succ k ih =>
    obtain ⟨ha,p,q,hp,hq,ht⟩ := t
    obtain ⟨z,w,hz,hw,hu⟩ := ih ht
    obtain ⟨j,y,hj,hji,hy,hyq,hh⟩ := h.shadow_between s hp hq (trail_end ht) ha
    exact ⟨j,y,hji,hy,hh,z,w,hz.trans_lt hj,hyq.trans_lt hw,hu⟩

lemma Layer.lift (h : Layer A F) (s : Sparse A)
    (t : Trail (· > ·) (shadow F) k i x) :
    ∃ j y, j < i ∧ x ≤ y ∧ Trail (· > ·) A k j y := by
  induction k generalizing i x with
  | zero =>
    obtain ⟨j,hj,hh⟩ := h.rise_source (shadow_pos.mp t).1
    exact ⟨j,x,hj,le_rfl,hh⟩
  | succ k ih =>
    obtain ⟨ha,p,q,hp,hq,ht⟩ := t
    obtain ⟨z,w,hz,hw,hu⟩ := ih ht
    obtain ⟨j,y,hj,hji,hy,hyq,hh⟩ := h.source_between s hp hq (trail_end ht) ha
    exact ⟨j,y,hji,hy,hh,z,w,hz.trans_le hj,hyq.trans_le hw,hu⟩

theorem Layer.decreasing (h : Layer A F) (s : Sparse A) (k : ℕ) :
    HasTrail (· > ·) A (k+1) ↔ HasTrail (· > ·) (shadow F) k := by
  constructor
  · rintro ⟨i,x,t⟩
    obtain ⟨j,y,_,_,u⟩ := h.project s t
    exact ⟨j,y,u⟩
  · rintro ⟨i,x,t⟩
    obtain ⟨j,y,hj,hy,u⟩ := h.lift s t
    obtain ⟨z,hz,hh⟩ := h.drop_source (shadow_pos.mp (trail_end t)).2
    exact ⟨i,z,hh,j,y,hj,hz.trans_le hy,u⟩

lemma Layer.increasing_bound (h : Layer A F) (t : Trail (· < ·) A k i x) :
    k < F (i+1) (x+1) := by
  induction k generalizing i x with
  | zero =>
    have := trail_end t
    rw [h.rule]
    omega
  | succ k ih =>
    obtain ⟨ha,j,y,hj,hy,u⟩ := t
    have b := (ih u).trans_le (h.mono (show j+1 ≤ i from hj) (show y+1 ≤ x from hy))
    have := h.right i x
    rw [h.rule]
    omega

lemma Layer.increasing_exists (h : Layer A F) (s : Sparse A)
    (hu : k < F m n) : ∃ i x, i < m ∧ x < n ∧ Trail (· < ·) A k i x := by
  induction m generalizing n k with
  | zero => simp [h.top] at hu
  | succ m ih =>
    induction n generalizing k with
    | zero => simp [h.left] at hu
    | succ n jh =>
      by_cases ha : 0 < A m n
      · refine ⟨m,n,by omega,by omega,?_⟩
        cases k with
        | zero => exact ha
        | succ k =>
          rw [(h.flat s ha).2.2] at hu
          exact ⟨ha,ih (Nat.lt_of_succ_lt_succ hu)⟩
      rw [h.rule] at hu
      by_cases hk : k < F m (n+1)
      · obtain ⟨i,x,hi,hx,t⟩ := ih hk
        exact ⟨i,x,by omega,hx,t⟩
      · obtain ⟨i,x,hi,hx,t⟩ := jh (show k < F (m+1) n by omega)
        exact ⟨i,x,hi,by omega,t⟩

theorem Layer.increasing (h : Layer A F) (s : Sparse A) (w : Window A m n) (k : ℕ) :
    HasTrail (· < ·) A k ↔ k < F m n := by
  constructor
  · rintro ⟨i,x,t⟩
    obtain ⟨hi,hx⟩ := w i x (trail_end t)
    exact (h.increasing_bound t).trans_le (h.mono hi hx)
  · intro hk
    obtain ⟨i,x,_,_,t⟩ := h.increasing_exists s hk
    exact ⟨i,x,t⟩

end SymmetricTableauxAndCodingBounds.Tableau
