import Cuts

noncomputable section
namespace WD
open scoped ComplexConjugate Matrix
open Finset
set_option autoImplicit false
variable {p e : ℕ}

lemma oddTones (p q x y : ℕ) (hx : Odd x) (hy : Odd y) :
    ∑ t : I p, conj (((z p q ^ N q)^x)^t.val) * ((z p q ^ N q)^y)^t.val =
      if x % N (p+1) = y % N (p+1) then (N p : ℂ) else 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hv := (root p q).pow (by unfold N; positivity)
    (show N (q+(p+1)) = N q * N (p+1) from pow_add _ _ _)
  have hr := hv.pow (by unfold N; positivity) (show N (p+1) = 2*N p by
    unfold N; rw [pow_succ, mul_comm])
  simp_rw [pow_succ (z p q ^ N q) (2*a), pow_succ (z p q ^ N q) (2*b), pow_mul (z p q ^ N q) 2, mul_pow, map_mul,
    mul_mul_mul_comm (conj _) (conj ((z p q ^ N q)^_)), normPhase hv (by unfold N; positivity),
    mul_one]
  rw [tones hr (by unfold N; positivity)]
  congr 1
  rw [show N (p+1) = 2*N p by unfold N; rw [pow_succ, mul_comm]]
  exact propext ⟨fun h => (Nat.ModEq.mul_left' 2 h).add_right 1, fun h =>
    Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (Nat.ModEq.add_right_cancel' 1 h)⟩

def slope (j : J p e) := c p (p+e) (idx j) % N (p+1)

lemma filterFT (i j : J p e) (m : ℕ) :
    ∑ r : I p, conj (ft p (p+e) (idx i) m r) * ft p (p+e) (idx j) m r =
    if slope i = slope j then (N p : ℂ)^2 else 0 := by
  have ho : Odd (2*m+1) := ⟨m,rfl⟩
  unfold ft wave
  rw [contract (fun y r => w r y) (N p) (by simp only [wc, wort, implies_true]),
    oddTones _ _ _ _ (ho.mul (oddC _ _ _)) (ho.mul (oddC _ _ _))]
  have h (x y : ℕ) : (2*m+1)*x % N (p+1) = (2*m+1)*y % N (p+1) ↔
      x % N (p+1) = y % N (p+1) :=
    ⟨Nat.ModEq.cancel_left_of_coprime (cop _ _ ho), Nat.ModEq.mul_left _⟩
  simp only [h]
  simp [slope, sq, mul_ite]

lemma collision (i j : J p e) (h : slope i = slope j) :
    a (idx i) ≡ a (idx j) [MOD N (p+1)] := by
  have hc : c p (p+e) (idx i) ≡ c p (p+e) (idx j) [MOD N (p+1)] := h
  have hh := (invSlope p (p+e) (idx i)).trans (invSlope p (p+e) (idx j)).symm
  have hh' := hh.trans (hc.symm.mul_left (a (idx j) * d (p+e)))
  rw [mul_assoc, mul_assoc (a (idx j)), mul_comm (a (idx i)), mul_comm (a (idx j))] at hh'
  exact Nat.ModEq.cancel_left_of_coprime
    (cop _ _ ((lift (p+e)).choose_spec.1.mul (oddC p (p+e) (idx i)))) hh'

def fiber (i : J p e) := univ.filter fun j : J p e => slope i = slope j

lemma small (i : J p e) (he : e ≤ 1) : (fiber i).card ≤ 4 := by
  rw [← card_range 4]
  apply card_le_card_of_injOn (fun j => 4*idx j / N (p+1))
  · intro j _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by unfold N; positivity)]
    exact Nat.mul_lt_mul_of_pos_left ((bound j).trans_le
      (Nat.pow_le_pow_right (by decide) (by lia))) (by decide)
  intro j hj k hk h
  have hr := Nat.ModEq.add_left_cancel' 1 (collision j k
    ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2))
  have h1 := Nat.mod_add_div (4*idx j) (N (p+1))
  dsimp only at h
  rw [show 4*idx j % N (p+1) = 4*idx k % N (p+1) from hr, h, Nat.mod_add_div] at h1
  exact unique (by lia)

lemma moments {X : Type} [DecidableEq X] (v : X → ℂ) (hv : Function.Injective v)
    (s : Finset X) (g : X → ℂ) (h : ∀ m < s.card, ∑ j ∈ s, g j * v j ^ m = 0) :
    ∀ i ∈ s, g i = 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    have step := ih (fun j => g j * (v j - v a)) (by
      intro m hm
      have h₁ := h (m+1) (by lia)
      have h₀ := h m (by lia)
      rw [sum_insert ha] at h₁ h₀
      simp_rw [pow_succ] at h₁
      calc
        _ = (∑ j ∈ s, g j * (v j ^ m * v j)) - (∑ j ∈ s, g j * v j ^ m) * v a := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by linear_combination h₁ - v a * h₀)
    have hz (i : X) (hi : i ∈ s) : g i = 0 :=
      (mul_eq_zero.mp (step i hi)).resolve_right
        (sub_ne_zero.mpr (hv.ne (by rintro rfl; contradiction)))
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have hh := h 0 (by lia)
      rw [sum_insert ha, sum_eq_zero (fun j hj => by rw [hz j hj, zero_mul])] at hh
      simpa using hh
    · exact hz i hi

def node (j : J p e) := (z p (p+e)^2)^u p (p+e) (idx j)

lemma distinct (p e : ℕ) : Function.Injective (node (p := p) (e := e)) := by
  intro i j h
  have hr := (root p (p+e)).pow (by unfold N; positivity)
    (show N (p+e+(p+1)) = 2*N (p+e+p) by unfold N; rw [← add_assoc, pow_succ, mul_comm])
  have hm := (phaseEq hr (by unfold N; positivity) _ _).mp h
  exact unique ((injectU p (p+e) _ _ (hm.of_dvd
    (pow_dvd_pow _ (by lia)))).eq_of_lt_of_lt (bound i) (bound j))

@[simp] lemma wzero (x : I p) : w 0 x = 1 := by simp [w]

lemma projection (i : J p e) (m : I p) (g : J p e → ℂ)
    (hg : ∑ j, g j • (A p e).col j = 0) :
    ∑ j ∈ fiber i, g j * base p (p+e) (idx j) m = 0 := by
  have hz (r : I p) : ∑ j, g j * base p (p+e) (idx j) m *
      ft p (p+e) (idx j) m r = 0 := by
    have h := congrFun hg ((split p e).symm (0,r), m)
    simpa [Finset.sum_apply, Matrix.col_apply, A, Function.swap, left, mul_assoc] using h
  have hs := Finset.sum_eq_zero (s := univ) (fun r _ =>
    congrArg (conj (ft p (p+e) (idx i) m r) * ·) (hz r) |>.trans (mul_zero _))
  simp only [Finset.mul_sum] at hs
  rw [sum_comm] at hs
  simp_rw [mul_left_comm (conj _) (g _ * _), ← Finset.mul_sum, filterFT, mul_ite,
    mul_zero, ← sum_filter, ← sum_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_right (by simp [N])

theorem fullA (hp : 2 ≤ p) (he : e ≤ 1) : (A p e).rank = Fintype.card (J p e) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := moments node (distinct p e) (fiber i)
    (fun j => g j * z p (p+e)^u p (p+e) (idx j)) (by
      intro m hm
      have hm' : m < N p := hm.trans_le ((small i he).trans
        (show 2^2 ≤ 2^p from Nat.pow_le_pow_right (by decide) hp))
      refine Eq.trans ?_ (projection i ⟨m,hm'⟩ g hg)
      refine sum_congr rfl fun j _ => ?_
      unfold node base
      rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      dsimp
      ring_nf) i (by simp [fiber])
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _
    ((root _ _).ne_zero (by unfold N; positivity)))

theorem fullB (p e : ℕ) : (B p e).rank = Fintype.card (J p e) := by
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hz (h : I (p+e)) : ∑ j, g j * high p (p+e) (idx j) h = 0 := by
    have hh := congrFun hg (0,h)
    simpa [Finset.sum_apply, Matrix.col_apply, B, ← mul_div_assoc,
      ← sum_div, div_eq_zero_iff, nonzero] using hh
  have hs := Finset.sum_eq_zero (s := univ) (fun (h : I (p+e)) _ =>
    congrArg (conj (high p (p+e) (idx i) h) * ·) (hz h) |>.trans (mul_zero _))
  simp only [Finset.mul_sum] at hs
  rw [sum_comm] at hs
  simp_rw [mul_left_comm (conj _) (g _), ← Finset.mul_sum, highOrt] at hs
  simpa [mul_ite, N] using hs

theorem exactRank (hp : 2 ≤ p) (he : e ≤ 1) : (V2 p e).rank = N (p+e) := by
  rw [factor]
  have h := Matrix.rank_mul_ge (A p e) (B p e)
  rw [fullA hp he, fullB] at h
  have hu := Matrix.rank_mul_le_left (A p e) (B p e)
  rw [fullA hp he] at hu
  have hc : Fintype.card (J p e) = N (p+e) := by simp [J, I, N, pow_add, mul_comm]
  lia

end WD
