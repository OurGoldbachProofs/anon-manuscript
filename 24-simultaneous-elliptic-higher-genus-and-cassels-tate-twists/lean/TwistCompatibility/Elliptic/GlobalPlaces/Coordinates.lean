import TwistCompatibility.Elliptic.GlobalPlaces.Unified

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces.Sources
open Descent
open TwistCompatibility.Upstream.Graph (row)
open Restoration (X)

variable (E : Normalized.Curve) (x : X E.places.card) (j : Fin 2)

/-- A representative for each of the two retained factors. -/
def value : ℤ :=
  (∏ i, (E.p i : ℤ) ^ (x.1 i j).val) * (-1)^(x.2.1 j).val * 2^(x.2.2 j).val

def vector : Pair := (value E x 0,value E x 1)

theorem value_ne : value E x j ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (by simp)) (by norm_num)
  exact fun i _ => pow_ne_zero _ (Int.natCast_ne_zero.mpr (E.prime_index i).1.ne_zero)

theorem vector_regular : Regular (vector E x) := ⟨value_ne E x 0,value_ne E x 1⟩

def AdditiveOnInts (g : ℤ → F) :=
  ∀ a b, a ≠ 0 → b ≠ 0 → g (a*b) = g a + g b

theorem value_map (g : ℤ → F) (hg : AdditiveOnInts g) :
    g (value E x j) = row (fun i => g (E.p i)) x.1 j +
      g (-1) * x.2.1 j + g 2 * x.2.2 j := by
  have h := hg 1 1 one_ne_zero one_ne_zero
  rw [mul_one,CharTwo.add_self_eq_zero] at h
  have ht (a : ℤ) (b : F) : g (a ^ b.val) = g a * b := by
    rcases (by decide : ∀ u : F, u = 0 ∨ u = 1) b with rfl|rfl
    · simp [h]
    rw [show (1:F).val = 1 by rfl,pow_one,mul_one]
  have hc (i : Fin E.places.card) : (E.p i : ℤ)^(x.1 i j).val ≠ 0 :=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr (E.prime_index i).1.ne_zero)
  have hn (S : Finset (Fin E.places.card)) : (∏ i ∈ S, (E.p i : ℤ)^(x.1 i j).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  have hp (S : Finset (Fin E.places.card)) : g (∏ i ∈ S, (E.p i : ℤ)^(x.1 i j).val) =
      ∑ i ∈ S, g (E.p i) * x.1 i j := by
    induction S using Finset.induction_on with
    | empty => simpa
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,hg _ _ (hc i) (hn S),ht,ih]
  rw [value,hg _ _ (mul_ne_zero (hn _) (by simp)) (by norm_num),
    hg _ _ (hn _) (by simp),hp,ht,ht]
  simp [TwistCompatibility.Upstream.Graph.row,Finset.sum_apply]

theorem sign : signBit (value E x j) = x.2.1 j := by
  rw [value_map E x j _ (fun _ _ => sign_mul)]
  simp [TwistCompatibility.Upstream.Graph.row,signBit,not_lt_of_ge (Int.natCast_nonneg _)]

theorem two :
    DyadicPadic.cl2 (value E x j) =
      (x.2.2 j,row E.core.e x.1 j + x.2.1 j,
       row E.core.e x.1 j + x.2.1 j + row E.f x.1 j) := by
  let g (a : ℤ) := DyadicPadic.cl2 a
  have hg (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : g (a*b) = g a + g b := by
    unfold g; rw [Int.cast_mul,DyadicPadic.cl_mul (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)]
  have h (i : Fin E.places.card) : g (E.p i) = (0,E.core.e i,E.core.e i+E.f i) := by
    let : Fact (E.p i).Prime := ⟨(E.prime_index i).1⟩
    unfold g; rw [Int.cast_natCast,cl_odd (E.prime_index i).2]
    rfl
  have hn : g (-1) = (0,1,1) := by unfold g; rw [Int.cast_neg,Int.cast_one,DyadicPadic.mn]
  have ht : g 2 = (1,0,0) := by unfold g; rw [Int.cast_ofNat,cl_two]
  have h₁ := value_map E x j (fun a => (g a).1)
    (fun a b ha hb => congrArg Prod.fst (hg a b ha hb))
  have h₂ := value_map E x j (fun a => (g a).2.1)
    (fun a b ha hb => congrArg (fun u => u.2.1) (hg a b ha hb))
  have h₃ := value_map E x j (fun a => (g a).2.2)
    (fun a b ha hb => congrArg (fun u => u.2.2) (hg a b ha hb))
  simp only [h,hn,ht,zero_mul,one_mul,add_zero,TwistCompatibility.Upstream.Graph.row,
    zero_smul,Finset.sum_const_zero,Pi.zero_apply,zero_add,add_smul,Finset.sum_add_distrib,
    Pi.add_apply] at h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ (h₃.trans (add_right_comm _ _ _)))

theorem at_other (i r : Fin E.places.card) [Fact (E.p i).Prime] :
    Odd.cl ((↑(E.p r : ℤ)) : ℚ_[E.p i]) =
      (if i = r then 1 else 0,E.core.W i r) := by
  change _ = (_,Normalized.interaction (E.p i) (E.p r))
  by_cases he : i = r
  · subst r
    simp [Normalized.interaction,Odd.cl_prime]
  let : Fact (E.p r).Prime := ⟨(E.prime_index r).1⟩
  have ht := E.p.injective.ne he
  rw [cl_unit_int (by simpa using ZMod.prime_ne_zero _ _ ht)]
  simp [Normalized.interaction,he,ht]

def oddPart (i : Fin E.places.card) : Boundary.Pair :=
  row (E.core.W i) x.1 + E.core.e i • x.2.1 + E.f i • x.2.2

theorem at_odd (i : Fin E.places.card) [Fact (E.p i).Prime] :
    Odd.cl (value E x j : ℚ_[E.p i]) = (x.1 i j,oddPart E x i j) := by
  let g (a : ℤ) := Odd.cl (a : ℚ_[E.p i])
  have hg (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : g (a*b) = g a + g b := by
    unfold g; rw [Int.cast_mul,Odd.cl_mul (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)]
  have h₁ := value_map E x j (fun a => (g a).1)
    (fun a b ha hb => congrArg Prod.fst (hg a b ha hb))
  have h₂ := value_map E x j (fun a => (g a).2)
    (fun a b ha hb => congrArg Prod.snd (hg a b ha hb))
  have hn : g (-1) = (0,E.core.e i) := by
    unfold g; rw [cl_unit_int (by simp),(E.supplementary i).1]
  have ht : g 2 = (0,E.f i) := by
    unfold g; rw [cl_unit_int (away_two (E.prime_index i).2),(E.supplementary i).2]
  have he (r : Fin E.places.card) : g (E.p r) =
      (if i = r then 1 else 0,E.core.W i r) := at_other E i r
  simp only [he,hn,ht,zero_mul,add_zero] at h₁ h₂
  simp only [TwistCompatibility.Upstream.Graph.row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at h₁
  exact Prod.ext h₁ h₂

end TwistCompatibility.Elliptic.GlobalPlaces.Sources
