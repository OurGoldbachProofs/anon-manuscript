module

public import GRHDeepExt.APShortIntervals
public import GRHDeep.TuranLinnik

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHDeep MeasureTheory Set Real
open scoped Classical

/-- Index a gap by its left prime. There is no restriction on its right endpoint. -/
def apLeft (q a : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter fun p => p.Prime ∧ p % q = a % q

def apNext (q a p : ℕ) : ℕ := sInf {r : ℕ | p < r ∧ r.Prime ∧ r % q = a % q}

def apGap (q a p : ℕ) : ℕ := apNext q a p - p

def apLong (q a : ℕ) (X H : ℝ) : Finset ℕ :=
  (apLeft q a X).filter fun p => H ≤ (apGap q a p : ℝ)

namespace APGap
variable {q a p r : ℕ} {X H : ℝ}

theorem next_spec (hq : 1 ≤ q) (ha : a.Coprime q) (p : ℕ) :
    p < apNext q a p ∧ (apNext q a p).Prime ∧ apNext q a p % q = a % q := by
  have he := Nat.forall_exists_prime_gt_and_modEq p (Nat.ne_of_gt hq) ha
  exact Nat.sInf_mem (s := {r : ℕ | p < r ∧ r.Prime ∧ r % q = a % q}) he

lemma gap_le (hr : p < r) (hp : r.Prime) (he : r % q = a % q) :
    apGap q a p + p ≤ r := by
  have h : apNext q a p ≤ r := Nat.sInf_le
    (s := {r : ℕ | p < r ∧ r.Prime ∧ r % q = a % q}) ⟨hr,hp,he⟩
  unfold apGap
  omega

/-- Each prime is counted in at most one reduced class. -/
lemma count (q : ℕ) (X H : ℝ) (hx : 0 ≤ X) :
    (∑ a ∈ reduced q, ((apLong q a X H).card:ℝ)) ≤ X := by
  classical
  calc
    _ ≤ ∑ a ∈ reduced q, ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, if p % q = a then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      obtain ⟨h₁,_,h₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_filter.mpr ⟨h₁,h₂.trans (Nat.mod_eq_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))⟩
    _ ≤ ∑ _p ∈ Finset.Icc 1 ⌊X⌋₊, (1:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases h : p % q ∈ reduced q <;> simp [h]
    _ ≤ X := by simpa [Nat.card_Icc] using Nat.floor_le hx

def strip (H : ℝ) (p : ℕ) := Ioc ((p:ℝ) + H/4) ((p:ℝ) + H/2)

lemma no_next (hh : 0 < H) (hp : p ∈ apLong q a X H) {x : ℝ} (hx : x ∈ strip H p)
    (hr : p < r) (hrp : r.Prime) (hre : r % q = a % q) : x + H/4 < r := by
  have h : (apGap q a p:ℝ) + p ≤ r := by exact_mod_cast gap_le hr hrp hre
  linarith [(Finset.mem_filter.mp hp).2,hx.2]

lemma pairwise (q a : ℕ) (X : ℝ) (hh : 0 < H) :
    (↑(apLong q a X H) : Set ℕ).PairwiseDisjoint (strip H) := by
  have sep {i j : ℕ} (hi : i ∈ apLong q a X H) (hj : j ∈ apLong q a X H)
      (hij : i < j) : Disjoint (strip H i) (strip H j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hp,he⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    linarith [hy.1,no_next hh hi hx hij hp he]
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact sep hi hj h
  · exact (sep hj hi h).symm

lemma measure (q a : ℕ) (hh : 0 < H) (hx : 0 ≤ X) :
    ((apLong q a X H).card:ℝ) * (H/4) ≤
      volume.real (emptyAP q a (H/4) (X+H) (H/4)) := by
  have hs : (⋃ p ∈ apLong q a X H, strip H p) ⊆ emptyAP q a (H/4) (X+H) (H/4) := by
    apply Set.iUnion₂_subset
    intro p hp x h
    have hu := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    refine ⟨⟨by linarith [h.1,Nat.cast_nonneg (α := ℝ) p],by linarith [h.2]⟩,?_⟩
    rintro ⟨r,hr,he,hl,hu'⟩
    exact hu'.not_gt (no_next hh hp h (Nat.cast_lt.mp
      (show (p:ℝ) < r by linarith [h.1])) hr he)
  refine le_trans ?_ (measureReal_mono hs (Progression.empty_finite _ _ _ _ _))
  rw [measureReal_biUnion_finset (pairwise q a X hh) (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne), ← nsmul_eq_mul, ← Finset.sum_const]
  exact le_of_eq (Finset.sum_congr rfl fun p _ => by
    rw [strip,volume_real_Ioc_of_le (by linarith)]; ring)

def cost (q : ℕ) (h Y : ℝ) : ℝ :=
  (∑ a ∈ reduced q, volume.real (emptyAP q a h Y h)) * h

lemma global (hg : PrimitiveGRH) (hq : 1 ≤ q) (hh : 4 ≤ H) (hm : (q:ℝ) ≤ H)
    (Y : ℝ) (hy : H ≤ Y) :
    cost q H Y ≤ 2*10^41*(q.totient:ℝ)^2*Y*log (3*Y)^2 := by
  have hp : 0 < H := by linarith
  have step (y : ℝ) (h : H ≤ y) (h' : y ≤ 2*H) :
      cost q H y ≤ 2*10^41*(q.totient:ℝ)^2*y*log (3*y)^2 := by
    have he := ap_empty_pairs hg H H q hh hq hm (by linarith) le_rfl
    refine le_trans ?_ (he.trans ?_)
    · exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ =>
        measureReal_mono (fun _ hw => ⟨⟨hw.1.1,hw.1.2.trans h'⟩,hw.2⟩)
          (Progression.empty_finite _ _ _ _ _)) hp.le
    have hypos := hp.trans_le h
    have hl := log_nonneg (show 1 ≤ 3*H by linarith)
    gcongr
    norm_num
  suffices aux : ∀ k : ℕ, ∀ y : ℝ, H ≤ y → y ≤ k →
      cost q H y ≤ 2*10^41*(q.totient:ℝ)^2*y*log (3*y)^2 from aux _ Y hy (Nat.le_ceil Y)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y h hyk
    by_cases hb : y ≤ 2*H
    · exact step y h hb
    have h2 : H ≤ y/2 := by linarith
    have h₀ : 0 < y := by linarith
    have hk : ⌈y/2⌉₊ < k := by
      have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ y/2)
      exact_mod_cast (by linarith : (⌈y/2⌉₊:ℝ) < k)
    have ha := ih _ hk (y/2) h2 (Nat.le_ceil _)
    have hc := ap_empty_pairs hg (y/2) H q (by linarith) hq (hm.trans h2) (by linarith) h2
    rw [show 2*(y/2) = y by ring] at hc
    refine le_trans ?_ ((add_le_add ha hc).trans ?_)
    · unfold cost
      rw [← add_mul,← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) hp.le
      refine le_trans ?_ (measureReal_union_le _ _)
      apply measureReal_mono _ (measure_union_ne_top (Progression.empty_finite _ _ _ _ _)
        (Progression.empty_finite _ _ _ _ _))
      intro x hx
      rcases le_total x (y/2) with h'|h'
      · exact Or.inl ⟨⟨hx.1.1,h'⟩,hx.2⟩
      · exact Or.inr ⟨⟨h',hx.1.2⟩,hx.2⟩
    have hl := log_nonneg (show 1 ≤ 3*(y/2) by linarith)
    have hw : (q.totient:ℝ)^2*y*log (3*(y/2))^2 ≤ (q.totient:ℝ)^2*y*log (3*y)^2 := by
      gcongr; linarith
    linarith only [hw,show 0 ≤ (q.totient:ℝ)^2*y*log (3*y)^2 by positivity]

end APGap

/-- Uniform tail including the terminal gaps. No AP Bertrand bound is assumed. -/
theorem ap_gap_tail (hg : PrimitiveGRH) (X H : ℝ) (q : ℕ) (hx : 4 ≤ X)
    (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) (hh : 1 ≤ H) :
    (∑ a ∈ reduced q, ((apLong q a X H).card:ℝ)) * H^2 ≤
      10^43 * (q.totient:ℝ)^2 * (X+H) * log (3*(X+H))^2 := by
  have hp : 0 < H := by linarith
  have h0 : 0 < X := by linarith
  by_cases hb : H ≤ 16 * (q:ℝ)
  · have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hl : 0 ≤ log (3*(q:ℝ)) := log_nonneg (by linarith)
    have he : H ≤ 16 * (8 * log (3*(X+H)) * q.totient) := by
      refine hb.trans (mul_le_mul_of_nonneg_left ((Turan.modulus_bound hq).trans ?_)
        (by norm_num))
      gcongr
      linarith
    refine (mul_le_mul ((APGap.count q X H h0.le).trans (le_add_of_nonneg_right hp.le))
      (pow_le_pow_left₀ hp.le he 2) (sq_nonneg _) (by positivity)).trans ?_
    linarith only [show 0 ≤ (q.totient:ℝ)^2*(X+H)*log (3*(X+H))^2 by positivity]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm := Finset.sum_le_sum (s := reduced q) (fun a _ => APGap.measure q a hp h0.le)
  rw [← Finset.sum_mul] at hm
  have he := (mul_le_mul_of_nonneg_right hm (show 0 ≤ H/4 by positivity)).trans
    (APGap.global hg hq (by linarith : 4 ≤ H/4) (by linarith) (X+H) (by linarith))
  linarith only [he,show 0 ≤ (q.totient:ℝ)^2*(X+H)*log (3*(X+H))^2 by positivity]

end
end GRHDeepExt
