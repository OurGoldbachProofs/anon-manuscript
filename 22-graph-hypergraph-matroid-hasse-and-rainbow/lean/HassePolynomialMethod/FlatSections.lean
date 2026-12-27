import HassePolynomialMethod.HermiteSection
import HassePolynomialMethod.MixedWindows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {K : Type*} [Field K]

theorem truncation_tail (g P : K[X]) {m : ℕ} (hm : 0 < m) :
    g ^ m ∣ (P.map C).eval (g + X) - J m g P := by
  have H := congrArg (eval g) (modByMonic_add_div (germ P) (X ^ m))
  rw [eval_add,← J_as_cut _ _ hm,eval_mul,eval_X_pow] at H
  refine ⟨eval g (germ P /ₘ X ^ m),?_⟩
  rw [← taylor_eval,← germ,← H,add_sub_cancel_left]

theorem substitution (a : K) (Y P : K[X]) :
    Y - C a ∣ (P.map C).eval Y - C (P.eval a) := by
  have hd : X - C a ∣ P - C (P.eval a) := by
    rw [dvd_iff_isRoot]
    show eval _ _ = _
    simp
  obtain ⟨Q,hQ⟩ := hd
  have H := congrArg (fun F : K[X] => (F.map C).eval Y) hQ
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    eval_sub,eval_mul,eval_X,eval_C] at H
  exact ⟨_,H⟩

/-- This section lifts ordinary values to constant jets. It discards the other jets. -/
theorem flatten {p e m : ℕ} [Fact p.Prime] [CharP K p] (hp : 0 < m) (hm : m ≤ p ^ e)
    (P : K[X]) (a : K) (ha : a ^ (p ^ e) = a) :
    (X - C a) ^ m ∣ J m (X ^ (p ^ e) - X) P - C (P.eval a) := by
  let g : K[X] := X ^ (p ^ e) - X
  have h : X - C a ∣ g := by
    rw [dvd_iff_isRoot]
    show eval a g = 0
    simp [g,ha]
  have e' : (X - C a) ^ (p ^ e) = g + X - C a := by
    rw [sub_pow_char_pow _ _ e (p := p),← map_pow,ha]
    simp [g]
  have dx := dvd_trans (pow_dvd_pow (X-C a) hm)
    (e'.symm ▸ substitution a (g+X) P : (X-C a) ^ (p^e) ∣ (P.map C).eval (g+X) - C (P.eval a))
  have dy := dvd_trans (pow_dvd_pow_of_dvd h m) (truncation_tail g P hp)
  simpa only [sub_sub_sub_cancel_left] using dvd_sub dx dy

theorem only_values {p e m : ℕ} [Fact p.Prime] [CharP K p] (hp : 0 < m) (hm : m ≤ p ^ e)
    (P : K[X]) (a : K) (ha : a ^ (p ^ e) = a) {j : ℕ} (hj : j < m) :
    (hasseDeriv j (J m (X ^ (p ^ e) - X) P)).eval a =
      if j = 0 then P.eval a else 0 := by
  have h := (jet_dvd _ _ _).mp (flatten hp hm P a ha) j hj
  rw [map_sub,eval_sub,sub_eq_zero] at h
  rw [h]
  by_cases he : j = 0
  · simp [he]
  · rw [hasseDeriv_C _ _ (Nat.pos_of_ne_zero he),eval_zero,ite_eq_right he]

theorem raw_table {S : Finset K} {m k : ℕ} (hm : 0 < m) :
    (∀ P : K[X], P.natDegree < S.card + k →
        (J m (nodePoly S) P = 0 ↔ ∀ a ∈ S, P.eval a = 0)) ↔
    (∀ j < k, J m (nodePoly S) (nodePoly S * X ^ j) = 0) := by
  have mon : (nodePoly S).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have ht := node_test (apart_field S)
  constructor
  · intro h j hj
    apply (h _ (by rw [mon.natDegree_mul (monic_X_pow _),node_degree,natDegree_X_pow]; omega)).mpr
    exact (ht _).mp (dvd_mul_right _ _)
  · intro h P hd
    constructor
    · intro he a ha
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [← J_value n _ P ((ht _).mp dvd_rfl a ha),he,eval_zero]
    · intro z
      obtain ⟨Q,rfl⟩ := (ht _).mpr z
      by_cases hz : Q = 0
      · simp [hz,J]
      rw [natDegree_mul mon.ne_zero hz,node_degree] at hd
      have hsum : nodePoly S * Q = ∑ i : Fin k, Q.coeff i • (nodePoly S * X ^ (i : ℕ)) := by
        conv => lhs; rhs; rw [as_sum_range_C_mul_X_pow' Q (n := k) (by omega)]
        rw [mul_sum,← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro i _
        rw [smul_eq_C_mul,mul_left_comm]
      rw [hsum,J_sum]
      exact sum_eq_zero fun i _ => by rw [h _ i.isLt,smul_zero]

section Corner
variable [DecidableEq K] {S : Finset K} {z : K}

theorem bounded_indicator (hz : z ∈ S) (n : ℕ) :
    ∃ P : K[X], P.natDegree ≤ S.card * n - 1 ∧
      ∀ a ∈ S, ∀ j < n, (hasseDeriv j P).eval a = if a = z ∧ j = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · exact ⟨0,by simp,by simp [hn]⟩
  obtain ⟨P,hP⟩ := selector (apart_field S) (fun _ => n) hz 0
  let g := divisor S (fun _ => n)
  have hm : g.Monic := divisor_monic _ _
  have hd : g.natDegree = S.card * n := by simp [g,divisor_degree]
  have hp := Nat.mul_pos (card_pos.mpr ⟨z,hz⟩) (Nat.pos_of_ne_zero hn)
  have ne : g ≠ 1 := by intro h; rw [h,natDegree_one] at hd; omega
  have hb := natDegree_modByMonic_lt P hm ne
  refine ⟨P %ₘ g,by omega,?_⟩
  have hv : g ∣ P - P %ₘ g := ⟨P /ₘ g,by rw [sub_eq_iff_eq_add',modByMonic_add_div]⟩
  intro a ha j hj
  have he := (divisor_test (apart_field S) (fun _ => n) _).mp hv a ha j hj
  rw [map_sub,eval_sub,sub_eq_zero] at he
  rw [← he,hP a ha j hj]
  split <;> simp_all only [ite_false]

def Steps (S : Finset K) (z : K) (M cost : ℕ) (A : ℕ → K[X]) : Prop :=
  (∀ r < M, (A r).natDegree ≤ S.card - 1 + cost * r) ∧
  (∀ a ∈ S, ∀ r < M, ∀ j < r, (hasseDeriv j (A r)).eval a = 0) ∧
  (∀ a ∈ S, ∀ j < M, (∑ r ∈ range (j+1), (hasseDeriv j (A r)).eval a) =
    if a = z ∧ j = 0 then 1 else 0)

theorem general_steps (hz : z ∈ S) (M : ℕ) : ∃ A, Steps S z M S.card A := by
  have h (n : ℕ) := bounded_indicator hz n
  choose P hp hv using h
  let E (n : ℕ) := if n = 0 then (0 : K[X]) else P n
  have hE (n : ℕ) : (E n).natDegree ≤ S.card * n - 1 := by
    by_cases hn : n = 0
    · simp [E,hn]
    · simpa [E,hn] using hp n
  have hs := card_pos.mpr ⟨z,hz⟩
  refine ⟨fun r => E (r+1) - E r,?_,?_,?_⟩
  · intro r _
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have := hE (r+1)
      rw [Nat.mul_succ] at this
      omega
    · have := hE r
      omega
  · intro a ha r _ j hj
    rw [map_sub,eval_sub]
    simp only [E,ite_eq_right (by omega : r+1 ≠ 0),ite_eq_right (by omega : r ≠ 0),
      hv _ a ha j hj,hv _ a ha j (by omega : j < r+1),sub_self]
  · intro a ha j _
    simp only [map_sub,eval_sub]
    rw [sum_range_sub (fun r => (hasseDeriv j (E r)).eval a)]
    simpa [E] using hv (j+1) a ha j (Nat.lt_succ_self _)

omit [DecidableEq K] in
theorem straight_at_node {h : K[X]} {m : ℕ} (hl : Straight h m) {a : K} (ha : h.eval a = 0)
    (hm : 0 < m) (P : K[X]) :
    (X - C a) ^ m ∣ J m h P - C (P.eval a) := by
  have hx : (X-C a)^m ∣ h + X - C a := by
    apply (jet_dvd _ _ _).mpr
    intro j hj
    have he := X_pow_dvd_iff.mp hl j hj
    rw [coeff_sub,germ_coeff,coeff_sub,sub_eq_zero] at he
    rw [← taylor_coeff,map_sub,map_add,taylor_X,taylor_C,← add_assoc,add_sub_cancel_right,coeff_add,
      taylor_coeff,he,eval_sub,coeff_C,coeff_X]
    simp [apply_ite,ha]
    rw [coeff_X]
    split <;> simp
  have dv : X-C a ∣ h := dvd_iff_isRoot.mpr ha
  have dx := dvd_trans hx (substitution a (h+X) P)
  have dy := dvd_trans (pow_dvd_pow_of_dvd dv m) (truncation_tail h P hm)
  simpa only [sub_sub_sub_cancel_left] using dvd_sub dx dy

/-- A straight displacement saves one degree at each step. -/
theorem flat_steps (hz : z ∈ S) {M : ℕ} (h : K[X]) (hl : Straight h M)
    (hd : h.natDegree ≤ S.card) (hv : ∀ a ∈ S, h.eval a = 0) :
    ∃ A, Steps S z M (S.card - 1) A := by
  obtain ⟨P,hP,hZ⟩ := bounded_indicator hz 1
  rw [mul_one] at hP
  have hs := card_pos.mpr ⟨z,hz⟩
  refine ⟨fun r => h ^ r * hasseDeriv r P,?_,?_,?_⟩
  · intro r _
    by_cases hh : P.natDegree < r
    · simp [hasseDeriv_eq_zero_of_lt_natDegree _ _ hh]
    refine natDegree_mul_le.trans ((Nat.add_le_add
      (natDegree_pow_le.trans (Nat.mul_le_mul_left r hd)) (natDegree_hasseDeriv_le _ _)).trans ?_)
    rw [Nat.sub_one_mul,Nat.mul_comm r]
    have := Nat.le_mul_of_pos_left r hs
    omega
  · intro a ha r _ j hj
    have dv : X-C a ∣ h := dvd_iff_isRoot.mpr (hv a ha)
    exact (jet_dvd _ r _).mp (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dv r) _) j hj
  · intro a ha j hj
    have hl' : Straight h (j+1) := dvd_trans (pow_dvd_pow _ hj) hl
    have he := (jet_dvd _ _ _).mp
      (straight_at_node hl' (hv a ha) (Nat.succ_pos _) P) j (Nat.lt_succ_self _)
    rw [map_sub,eval_sub,sub_eq_zero,J,map_sum,eval_finsetSum] at he
    rw [he]
    by_cases hj' : j = 0
    · subst j
      simpa using hZ a ha 0 Nat.one_pos
    · rw [hasseDeriv_C _ _ (Nat.pos_of_ne_zero hj'),eval_zero,ite_eq_right (fun h => hj' h.2)]
end Corner

section Extremal
variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq K]
variable {S : I → Finset K} {z : I → K}

/-- Each retained multi-index gives a necessary degree, even if the jets at
the exceptional point other than its value are completely unspecified. -/
theorem lower_corner (hz : ∀ i, z i ∈ S i) (D : Finset (I → ℕ))
    (down : ∀ j b, (∀ i, j i ≤ b i) → b ∈ D → j ∈ D)
    (c : T → K) (P : I → T → K[X]) (atZ : mixed c P z 0 ≠ 0)
    (off : ∀ a, (∀ i, a i ∈ S i) → a ≠ z → ∀ j ∈ D, mixed c P a j = 0)
    {b : I → ℕ} (hb : b ∈ D) :
    ∃ t, c t ≠ 0 ∧ (∑ i, ((S i).card - 1) * (b i + 1)) ≤ ∑ i, (P i t).natDegree := by
  let w (i : I) (a : K) := if a = z i then 1 else b i + 1
  have h := corner_degree S (fun _ => apart_field _) w z hz (by simp [w]) c P atZ
    (fun a ha ne j hj => off a ha ne j (down j b (fun i => by
      have hh := hj i
      unfold w at hh
      split at hh <;> omega) hb))
  have hw (i : I) : (∑ a ∈ (S i).erase (z i), w i a) = ((S i).card - 1) * (b i + 1) := by
    rw [sum_congr rfl (g := fun _ => b i + 1) (fun a ha => ite_eq_right (mem_erase.mp ha).1)]
    simp [card_erase_of_mem (hz i)]
  simp_rw [hw] at h
  exact h

/-- Sum the tensor increments only over a lower set. The output is a single
jet at the corner, with independent degree costs on the different axes. -/
theorem sparse_corner (D : Finset (I → ℕ)) (down : ∀ j b, (∀ i, j i ≤ b i) → b ∈ D → j ∈ D)
    (M cost : I → ℕ) (bd : ∀ b ∈ D, ∀ i, b i < M i)
    (step : ∀ i, ∃ A, Steps (S i) (z i) (M i) (cost i) A) :
    ∃ P : I → ↥D → K[X],
      (∀ t : ↥D, (∑ i, (P i t).natDegree) ≤ ∑ i, ((S i).card - 1 + cost i * t.val i)) ∧
      ∀ a, (∀ i, a i ∈ S i) → ∀ j ∈ D,
        mixed (fun _ => 1) P a j = if a = z ∧ j = 0 then 1 else 0 := by
  classical
  choose A hA using step
  refine ⟨fun i t => A i (t.val i),fun t => sum_le_sum fun i _ =>
    (hA i).1 _ (bd _ t.property i),?_⟩
  intro a ha j hj
  let L (i : I) (r : ℕ) := (hasseDeriv (j i) (A i r)).eval (a i)
  let B := Fintype.piFinset fun i => range (j i + 1)
  have sub : B ⊆ D := fun b hb => down b j (fun i => Nat.le_of_lt_succ
    (mem_range.mp (Fintype.mem_piFinset.mp hb i))) hj
  have eq : (∑ b ∈ B, ∏ i, L i (b i)) = ∑ b ∈ D, ∏ i, L i (b i) := by
    apply sum_subset sub
    intro b hb hnb
    obtain ⟨i,hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hnb)
    apply prod_eq_zero (mem_univ i)
    exact (hA i).2.1 _ (ha i) _ (bd _ hb i) _ (Nat.lt_of_not_ge
      (fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h))))
  have hh (i : I) : (∑ r ∈ range (j i+1), L i r) =
      if a i = z i ∧ j i = 0 then 1 else 0 := (hA i).2.2 _ (ha i) _ (bd _ hj i)
  simp only [mixed,one_mul]
  rw [sum_coe_sort D (fun b => ∏ i, L i (b i)),← eq,← prod_univ_sum]
  simp_rw [hh]
  rw [Fintype.prod_ite_zero,prod_const_one]
  simp only [forall_and,← funext_iff,Pi.zero_def]
end Extremal

section Total
variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq K]
variable {S : I → Finset K} {z : I → K} {k L : ℕ}

open scoped Classical in
def staircase (I : Type*) [Fintype I] (k : ℕ) :=
  (Fintype.piFinset fun _ : I => range (k+1)).filter fun j => (∑ i, j i) ≤ k

theorem in_staircase {j : I → ℕ} : j ∈ staircase I k ↔ (∑ i, j i) ≤ k := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact Fintype.mem_piFinset.mpr fun i =>
    mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans h))

theorem stair_down (u v : I → ℕ) (h : ∀ i, u i ≤ v i) (hv : v ∈ staircase I k) :
    u ∈ staircase I k :=
  in_staircase.mpr ((sum_le_sum fun i _ => h i).trans (in_staircase.mp hv))

theorem total_lower (hz : ∀ i, z i ∈ S i) (i₀ : I)
    (c : T → K) (P : I → T → K[X]) (atZ : mixed c P z 0 ≠ 0)
    (off : ∀ a, (∀ i, a i ∈ S i) → a ≠ z → ∀ j, (∑ i, j i) ≤ k → mixed c P a j = 0) :
    ∃ t, c t ≠ 0 ∧ (∑ i, ((S i).card - 1)) + ((S i₀).card - 1) * k ≤
      ∑ i, (P i t).natDegree := by
  classical
  let b : I → ℕ := fun i => if i = i₀ then k else 0
  have hb : b ∈ staircase I k := in_staircase.mpr (by simp [b])
  have h := lower_corner hz _ stair_down c P atZ
    (fun a ha ne j hj => off a ha ne j (in_staircase.mp hj)) hb
  simpa [b,Nat.mul_succ,sum_add_distrib,add_comm] using h

/-- Total order k+1. The shorter axes can be arbitrary. If an axis of
size L+1 exists, total_lower proves that this bound cannot be reduced. -/
theorem total_upper (hz : ∀ i, z i ∈ S i) (size : ∀ i, (S i).card ≤ L+1)
    (long : ∀ i, (S i).card = L+1 → ∃ h : K[X], Straight h (k+1) ∧
      h.natDegree ≤ (S i).card ∧ ∀ a ∈ S i, h.eval a = 0) :
    ∃ P : I → ↥(staircase I k) → K[X],
      (∀ t, (∑ i, (P i t).natDegree) ≤ (∑ i, ((S i).card - 1)) + L * k) ∧
      ∀ a, (∀ i, a i ∈ S i) → ∀ j, (∑ i, j i) ≤ k →
        mixed (fun _ => 1) P a j = if a = z ∧ j = 0 then 1 else 0 := by
  classical
  have steps (i : I) : ∃ A, Steps (S i) (z i) (k+1) L A := by
    by_cases he : (S i).card = L+1
    · obtain ⟨h,hl,hd,hv⟩ := long i he
      have hh := flat_steps (hz i) h hl hd hv
      rwa [show (S i).card - 1 = L by omega] at hh
    obtain ⟨A,ha,hb,hc⟩ := general_steps (hz i) (k+1)
    refine ⟨A,fun r hr => (ha r hr).trans (Nat.add_le_add_left ?_ _),hb,hc⟩
    exact Nat.mul_le_mul_right r (by have := size i; omega)
  have bd (b : I → ℕ) (hb : b ∈ staircase I k) (i : I) : b i < k+1 :=
    Nat.lt_succ_of_le ((single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (in_staircase.mp hb))
  obtain ⟨P,hP,hj⟩ := sparse_corner _ stair_down (fun _ => k+1) (fun _ => L) bd steps
  refine ⟨P,fun t => (hP t).trans ?_,fun a ha j h => hj a ha j (in_staircase.mpr h)⟩
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left L (in_staircase.mp t.property)) _
end Total
end HassePolynomialMethod
