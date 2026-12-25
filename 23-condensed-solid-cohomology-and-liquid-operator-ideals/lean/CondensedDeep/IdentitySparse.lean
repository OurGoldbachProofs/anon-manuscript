import CondensedAnalytic.OperatorIdeals.C4

/-! Turning a finite half-nuclear expansion of the identity into an exact
expansion of every matrix with sparse columns. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
open Finset
open CondensedAnalytic.OperatorIdeals
open CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Sparse

variable {ι D : Type} [Fintype ι] [Fintype D] 
  {b L : ℕ}

/-- Every mask meets each color in at most L+1 points. -/
theorem color [DecidableEq ι] (hb : 0 < b) (hL : Fintype.card ι ^ 2 * 3^64 < 2^L)
    (S : ι → Finset ι) (hs : ∀ j, (S j).card ≤ 64*b) :
    ∃ f : ι → Fin b, ∀ j t, ((S j).filter fun i => f i = t).card ≤ L+1 := by
  let g : ι × ι → ι → ι := fun z _ => z.1
  let s : ι × ι → Finset ι := fun z => (S z.2).erase z.1
  have h₁ : 0 < (Fintype.card (Fin b) : ℝ) := by simpa
  have h₂ : Fintype.card (ι × ι) * 3^64 < 2^L := by
    simpa only [Fintype.card_prod,sq] using hL
  obtain ⟨f,hf⟩ := Hash.all_masks h₁ h₂ g s (by simp [g,s])
    (fun z => card_erase_le.trans (by simpa using hs z.2))
  refine ⟨f,fun j t => ?_⟩
  by_cases h : ∃ i, f i = t
  · obtain ⟨i,rfl⟩ := h
    let v := (s (i,j)).filter (fun a => f a = f i)
    have hv : v.card ≤ L := hf (i,j)
    have hsub : ((S j).filter fun a => f a = f i) ⊆ insert i v := by
      intro a ha
      by_cases he : a = i
      · exact mem_insert.mpr (.inl he)
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_erase.mpr ⟨he,(mem_filter.mp ha).1⟩,(mem_filter.mp ha).2⟩))
    exact (card_le_card hsub).trans ((card_insert_le i v).trans (Nat.add_le_add_right hv _))
  push Not at h
  simp [h]

def ordinal (f : ι → Fin b) (i : ι) : ℕ :=
  ((Fintype.equivFin {a // f a = f i}) ⟨i,rfl⟩).val

theorem ordinal_inj (f : ι → Fin b) {i j : ι} (e : f i = f j)
    (h : ordinal f i = ordinal f j) : i = j := by
  have aux (k : ι) (hk : f k = f j) :
      ordinal f k = ((Fintype.equivFin {a // f a = f j}) ⟨k,hk⟩).val := by
    unfold ordinal
    generalize f j = z at hk ⊢
    subst z
    rfl
  rw [aux i e,aux j rfl] at h
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext h))

/-- Split large color classes without losing the column occupancy bound. -/
theorem chunks (hd : 0 < Fintype.card D) (hn : Fintype.card ι ≤ b * Fintype.card D)
    (S : ι → Finset ι) (f : ι → Fin b)
    (hf : ∀ j t, ((S j).filter fun i => f i = t).card ≤ L+1) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (g : ι → κ) (v : ι → D),
      Fintype.card κ ≤ 2*b ∧ (∀ i j, g i = g j → v i = v j → i = j) ∧
      ∀ j k, ((S j).filter fun i => g i = k).card ≤ L+1 := by
  let d := Fintype.card D
  let m (t : Fin b) := Fintype.card {a // f a = t}
  let κ := Σ t : Fin b, Fin (m t / d + 1)
  have cap : (∑ t, m t / d) ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [sum_mul]
    have he : (∑ t, m t) = Fintype.card ι := by
      simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    exact (sum_le_sum (fun t _ => Nat.div_mul_le_self (m t) d)).trans (he.le.trans hn)
  let g (i : ι) : κ := ⟨f i,⟨ordinal f i / d,Nat.lt_succ_of_le
    (Nat.div_le_div_right ((Fintype.equivFin {a // f a = f i}) ⟨i,rfl⟩).isLt.le)⟩⟩
  let v (i : ι) : D := (Fintype.equivFin D).symm ⟨ordinal f i % d, Nat.mod_lt _ hd⟩
  refine ⟨κ,inferInstance,inferInstance,g,v,?_,?_,?_⟩
  · simp only [κ,Fintype.card_sigma,Fintype.card_fin,sum_add_distrib,sum_const,card_univ,
      smul_eq_mul,mul_one]
    omega
  · intro i j hg hv
    have hq : ordinal f i / d = ordinal f j / d :=
      congrArg (fun z : κ => z.2.val) hg
    have hr : ordinal f i % d = ordinal f j % d :=
      congrArg Fin.val ((Fintype.equivFin D).symm.injective hv)
    apply ordinal_inj f (congrArg Sigma.fst hg)
    calc
      _ = _ := (Nat.div_add_mod (ordinal f i) d).symm
      _ = _ := by rw [hq,hr,Nat.div_add_mod]
  intro j k
  refine (card_le_card ?_).trans (hf j k.1)
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,congrArg Sigma.fst (mem_filter.mp hi).2⟩


variable {κ : Type} [DecidableEq κ]

lemma part_norm (g : ι → κ) (v : ι → D)
    (hinj : ∀ i j, g i = g j → v i = v j → i = j) (k : κ) (y : D → ℝ) :
    (∑ i, |if g i = k then y (v i) else 0|) ≤ ∑ a, |y a| := by
  classical
  let I := univ.filter fun i => g i = k
  have hv : Set.InjOn v ↑I := by
    intro i hi j hj
    exact hinj i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have H : (∑ i, |if g i = k then y (v i) else 0|) = ∑ a ∈ I.image v, |y a| := by
    rw [sum_image hv]
    simp [I,sum_filter,apply_ite abs]
  rw [H]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

lemma weighted_norm [DecidableEq ι] (g : ι → κ) (v : ι → D)
    (k : κ) (x : D → ℝ) (S : ι → Finset ι) (E : ι → ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hcE : ∀ i j, |E i j| ≤ c) (hz : ∀ i j, i ∉ S j → E i j = 0)
    (hcap : ∀ j, ((S j).filter fun i => g i = k).card ≤ L+1) :
    ‖fun j => ∑ i, if g i = k then x (v i) * E i j else 0‖ ≤ ((L:ℝ)+1)*c*‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((L:ℝ)+1)*c*‖x‖)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  let I := (S j).filter fun i => g i = k
  have he : (∑ i, if g i = k then x (v i) * E i j else 0) =
      ∑ i ∈ I, x (v i) * E i j := by
    rw [show I = _ from rfl,sum_filter]
    apply (Fintype.sum_subset ?_).symm
    intro i hi
    by_contra h
    simp [hz _ _ h] at hi
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ I, ‖x‖*c := sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x (v i))
        (hcE _ _) (abs_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : (I.card:ℝ) ≤ L+1 := by exact_mod_cast hcap j
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖x‖*c)).trans_eq (by ring)

variable [DecidableEq ι] [DecidableEq D]

theorem lift_cost [Fintype κ] (g : ι → κ) (v : ι → D)
    (hinj : ∀ i j, g i = g j → v i = v j → i = j)
    (S : ι → Finset ι) (E : ι → ι → ℝ) {c a : ℝ}
    (hc : 0 ≤ c) (hcE : ∀ i j, |E i j| ≤ c) (hz : ∀ i j, i ∉ S j → E i j = 0)
    (hcap : ∀ j k, ((S j).filter fun i => g i = k).card ≤ L+1)
    (hid : HalfCost (eye (ι := D)) a) :
    HalfCost E ((Fintype.card κ:ℝ)^2 * (((L:ℝ)+1)*c) * a) := by
  obtain ⟨τ,ft,x,y,he,hb⟩ := hid
  let X (s : κ × τ) (j : ι) := ∑ z, if g z = s.1 then x s.2 (v z) * E z j else 0
  let Y (s : κ × τ) (i : ι) := if g i = s.1 then y s.2 (v i) else 0
  refine ⟨κ × τ,inferInstance,X,Y,?_,?_⟩
  · intro i j
    have h₁ (k : κ) :
        (∑ t, Y (k,t) i * X (k,t) j) =
          if g i = k then ∑ t, y t (v i) * X (k,t) j else 0 := by
      by_cases h : g i = k <;> simp [Y,h]
    rw [Fintype.sum_prod_type]
    simp_rw [h₁]
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    simp only [X,mul_sum]
    rw [sum_comm]
    have h₂ (z : ι) :
        (∑ t, y t (v i) * (if g z = g i then x t (v z) * E z j else 0)) =
          if i = z then E z j else 0 := by
      by_cases h : g z = g i
      · simp only [h,ite_true,← mul_assoc,← sum_mul,← he]
        have h' : v i = v z ↔ i = z := ⟨hinj i z h.symm,congrArg v⟩
        simp [eye,h']
      have h' : i ≠ z := fun e => h (congrArg g e.symm)
      simp [h,h']
    simp_rw [h₂]
    simp
  let d := ((L:ℝ)+1)*c
  have hd : 0 ≤ d := by unfold d; positivity
  let w (t : τ) := ‖x t‖ * ∑ a, |y t a|
  have h₁ (s : κ × τ) :
      Real.sqrt (‖X s‖ * ∑ i, |Y s i|) ≤ Real.sqrt d * Real.sqrt (w s.2) := by
    rw [← Real.sqrt_mul hd]
    apply Real.sqrt_le_sqrt
    unfold w
    rw [← mul_assoc]
    exact mul_le_mul (weighted_norm g v s.1 (x s.2) S E hc hcE hz (fun j => hcap j _))
      (part_norm g v hinj s.1 (y s.2)) (sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg hd (norm_nonneg _))
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (sum_le_sum (s := univ) (fun s _ => h₁ s)) 2).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_pow,Real.sq_sqrt hd]
  change _ ≤ _ * d * a
  rw [mul_assoc _ d a,mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hd) (by positivity)

theorem sparse_cost (hb : 0 < b) (hL : Fintype.card ι ^ 2 * 3^64 < 2^L)
    (S : ι → Finset ι) (hs : ∀ j, (S j).card ≤ 64*b)
    (hd : 0 < Fintype.card D) (hn : Fintype.card ι ≤ b * Fintype.card D)
    (E : ι → ι → ℝ) {c a : ℝ}
    (hc : 0 ≤ c) (hcE : ∀ i j, |E i j| ≤ c) (hz : ∀ i j, i ∉ S j → E i j = 0)
    (ha : 0 ≤ a) (hid : HalfCost (eye (ι := D)) a) :
    HalfCost E ((2*(b:ℝ))^2 * (((L:ℝ)+1)*c) * a) := by
  obtain ⟨f,hf⟩ := color hb hL S hs
  obtain ⟨κ,ft,dk,g,v,hg,hinj,hcap⟩ := chunks hd hn S f hf
  have h : (Fintype.card κ:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast hg
  refine (lift_cost g v hinj S E hc hcE hz hcap hid).mono ?_
  gcongr

theorem sparse_nine {p k : ℕ} [Fact p.Prime] (hp : 11 ≤ p) (hk : p ≤ 2^k)
    (hb : 0 < b) (hL : Fintype.card ι ^ 2 * 3^64 < 2^L)
    (S : ι → Finset ι) (hs : ∀ j, (S j).card ≤ 64*b)
    (hn : Fintype.card ι ≤ b * p^18)
    (E : ι → ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hcE : ∀ i j, |E i j| ≤ c) (hz : ∀ i j, i ∉ S j → E i j = 0) :
    HalfCost E ((2*(b:ℝ))^2 * (((L:ℝ)+1)*c) * (1000000*(k:ℝ)*(p:ℝ)^29)) := by
  obtain ⟨h₁,h₂⟩ := Further.fit hp hk
  have hid := (Further.finite9 hp h₁).mono (mul_le_mul_of_nonneg_right h₂ (by positivity))
  refine sparse_cost hb hL S hs ?_ ?_ E hc hcE hz (by positivity) hid
  · exact Fintype.card_pos
  simpa [Further.Parameter,ZMod.card] using hn

end CondensedDeep.Sparse
