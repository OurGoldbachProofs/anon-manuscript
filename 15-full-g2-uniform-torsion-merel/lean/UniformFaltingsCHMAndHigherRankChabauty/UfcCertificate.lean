import UniformFaltingsCHMAndHigherRankChabauty.UfcModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial

structure Row where
  p : ℤ
  q : ℤ
  r : ℤ

def Row.x (w : Row) : ℚ := (w.p : ℚ) / w.q
def Row.y (w : Row) : ℚ := (w.r : ℚ) / (w.q : ℚ) ^ 3

def Six.value (s : Six) (p q : ℤ) : ℤ :=
  s.a*p^6 + s.b*p^5*q + s.c*p^4*q^2 + s.d*p^3*q^3 +
    s.e*p^2*q^4 + s.f*p*q^5 + s.g*q^6

def valid (s : Six) (w : Row) : Bool :=
  decide (0 < w.q ∧ 0 < w.r ∧ s.value w.p w.q = w.r ^ 2)

def step (a b : Row) : Bool :=
  decide (0 < a.q ∧ 0 < b.q ∧ a.p * b.q < b.p * a.q)

def links : List Row → Bool
  | a :: b :: t => step a b && links (b :: t)
  | _ => true

def test (s : Six) (t : List Row) : Bool := t.all (valid s) && links t

theorem orderedRows {t : List Row} (h : links t = true) :
    (t.map Row.x).Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise, List.isChain_map]
  induction t with
  | nil => exact .nil
  | cons a t ih =>
    cases t with
    | nil => exact .singleton _
    | cons b t =>
      rw [links, Bool.and_eq_true] at h
      obtain ⟨u,v,w⟩ := of_decide_eq_true h.1
      exact .cons_cons ((div_lt_div_iff₀ (by exact_mod_cast u : (0:ℚ) < a.q)
        (by exact_mod_cast v : (0:ℚ) < b.q)).2 (by exact_mod_cast w)) (ih h.2)

theorem rowEquation {s : Six} {w : Row} (h : valid s w = true) :
    0 < w.y ∧ w.y ^ 2 = s.poly.eval w.x := by
  obtain ⟨u,v,z⟩ := of_decide_eq_true h
  have hq : (0 : ℚ) < w.q := by exact_mod_cast u
  have hr : (0 : ℚ) < w.r := by exact_mod_cast v
  refine ⟨div_pos hr (pow_pos hq _), ?_⟩
  have he := congrArg (Int.cast : ℤ → ℚ) z
  unfold Six.value at he
  push_cast at he
  simp only [Six.poly, Row.x, Row.y, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination -he

def signed (b : Bool) (w : Row) : Chart :=
  (some w.x, if b then w.y else -w.y)

def points (b : Bool) (t : List Row) := (t.map (signed b)).toFinset

theorem signedCount (b : Bool) {t : List Row} (h : links t = true) :
    (points b t).card = t.length := by
  have hpair := List.pairwise_map.mp (orderedRows h)
  unfold points
  rw [List.toFinset_card_of_nodup, List.length_map]
  apply List.pairwise_map.mpr
  apply hpair.imp
  intro a c hac he
  exact ne_of_lt hac (Option.some.inj (congrArg Prod.fst he))

theorem checkedPoints {s : Six} {t : List Row} (h : test s t = true) :
    ∃ S : Finset Chart, S.card = 2 * t.length ∧ ∀ P ∈ S, On s.poly P := by
  rw [test, Bool.and_eq_true, List.all_eq_true] at h
  have good (b : Bool) (P : Chart) (hp : P ∈ points b t) :
      On s.poly P ∧ (if b then 0 < P.2 else P.2 < 0) := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨hpw,he⟩ := rowEquation (h.1 w hw)
    cases b <;> simp [On, signed, he, hpw]
  have hd : Disjoint (points true t) (points false t) := by
    apply Finset.disjoint_left.mpr
    intro P hp hn
    exact lt_asymm (show 0 < P.2 from (good true P hp).2)
      (show P.2 < 0 from (good false P hn).2)
  refine ⟨points true t ∪ points false t, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, signedCount _ h.2, signedCount _ h.2, two_mul]
  · intro P hp
    exact (Finset.mem_union.mp hp).elim (fun u => (good true P u).1)
      (fun u => (good false P u).1)

end Ufc
