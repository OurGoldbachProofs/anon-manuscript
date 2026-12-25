import AlgebraicLifting.Core.Exact

/-! # Lattice points in a weighted simplex

Euclidean division tiles the positive orthant by boxes. The boundary
cost of counting entire boxes is a fixed additive shift in the radius.
-/
noncomputable section
namespace AlgebraicLifting.Core.Simplex
open Filter Topology Finset Asymptotics
variable {ι : Type} [Fintype ι]

def Points (w : ι → ℕ) (N : ℕ) := {x : ι → ℕ // ∑ i, x i * w i ≤ N}

def count (w : ι → ℕ) (N : ℕ) := Nat.card (Points w N)

theorem finite (w : ι → ℕ) (hw : ∀ i, 0 < w i) (N : ℕ) : Finite (Points w N) := by
  let f (x : Points w N) : ι → Fin (N+1) := fun i =>
    ⟨x.val i, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (hw i)).trans
      ((single_le_sum (f := fun j => x.val j * w j) (fun j _ => Nat.zero_le _) (mem_univ i)).trans
        x.property))⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

theorem ordinary (N : ℕ) :
    count (fun _ : ι => 1) N = (N + Fintype.card ι).choose (Fintype.card ι) := by
  classical
  let Y := {y : Option ι → ℕ // ∑ i, y i = N}
  let f : Points (fun _ : ι => 1) N ≃ Y :=
    { toFun x := ⟨fun j => Option.elim j (N - ∑ i, x.val i) x.val, by
        rw [Fintype.sum_option]
        exact Nat.sub_add_cancel (by simpa using x.property)⟩
      invFun y := ⟨fun i => y.val (some i), by
        have h := y.property
        rw [Fintype.sum_option] at h
        simp only [mul_one]
        omega⟩
      left_inv x := rfl
      right_inv y := by
        apply Subtype.ext
        funext i
        cases i with
        | none =>
          have h := y.property
          rw [Fintype.sum_option] at h
          change N - ∑ i, y.val (some i) = y.val none
          omega
        | some => rfl }
  let e : (Option ι → ℕ) ≃ Multiset (Option ι) :=
    Finsupp.equivFunOnFinite.symm.trans
      ⟨Finsupp.toMultiset,Multiset.toFinsupp,Finsupp.toMultiset_toFinsupp,Multiset.toFinsupp_toMultiset⟩
  have he (x : Option ι → ℕ) : (e x).card = ∑ i, x i := by
    change (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm x)).card = _
    rw [Finsupp.card_toMultiset,Finsupp.sum_fintype _ _ (by simp)]
    rfl
  let g : Y ≃ Sym (Option ι) N :=
    e.subtypeEquiv (p := fun x => ∑ i, x i = N) (q := fun x => x.card = N) (fun x => by rw [he])
  rw [count,Nat.card_congr (f.trans g),Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,
    Fintype.card_option,show Fintype.card ι + 1 + N - 1 = N + Fintype.card ι by omega]
  exact Nat.choose_symm_add

theorem boxes (w : ι → ℕ) (hw : ∀ i, 0 < w i) (N : ℕ) :
    count (fun _ : ι => 1) N ≤ count w N * ∏ i, w i ∧
    count w N * ∏ i, w i ≤ count (fun _ : ι => 1) (N + ∑ i, w i) := by
  let _ := finite w hw N
  let _ := finite (fun _ : ι => 1) (fun _ => Nat.one_pos) (N + ∑ i, w i)
  let B := (i : ι) → Fin (w i)
  let f : Points (fun _ : ι => 1) N → Points w N × B := fun x =>
    (⟨fun i => x.val i / w i, (sum_le_sum fun i _ => Nat.div_mul_le_self _ _).trans
        (by simpa using x.property)⟩, fun i => ⟨x.val i % w i, Nat.mod_lt _ (hw i)⟩)
  let g : Points w N × B → Points (fun _ : ι => 1) (N + ∑ i, w i) := fun x =>
    ⟨fun i => x.1.val i * w i + (x.2 i).val, by
      simp only [mul_one,sum_add_distrib]
      exact Nat.add_le_add x.1.property (sum_le_sum fun i _ => (x.2 i).isLt.le)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    have hd : x.val i / w i = y.val i / w i := congrArg (fun z => z.1.val i) h
    have hm : x.val i % w i = y.val i % w i := congrArg (fun z => (z.2 i).val) h
    exact (Nat.div_add_mod (x.val i) (w i)).symm.trans (by rw [hd,hm,Nat.div_add_mod])
  have hg : Function.Injective g := by
    intro x y h
    have he (i : ι) : (x.2 i).val + w i * x.1.val i = (y.2 i).val + w i * y.1.val i := by
      simpa [g,mul_comm,add_comm] using congrArg (fun z => z.val i) h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simpa [Nat.add_mul_div_left _ _ (hw i),Nat.div_eq_of_lt (x.2 i).isLt,
        Nat.div_eq_of_lt (y.2 i).isLt] using congrArg (· / w i) (he i)
    · funext i
      apply Fin.ext
      simpa [Nat.mod_eq_of_lt (x.2 i).isLt,Nat.mod_eq_of_lt (y.2 i).isLt]
        using congrArg (· % w i) (he i)
  simpa only [count, Nat.card_prod, B, Nat.card_pi, Nat.card_fin] using
    And.intro (Nat.card_le_card_of_injective f hf) (Nat.card_le_card_of_injective g hg)

theorem ordinary_limit (r : ℕ) :
    Tendsto (fun N : ℕ => (count (fun _ : ι => 1) (N+r) : ℝ) / (N:ℝ)^Fintype.card ι)
      atTop (𝓝 (1 / ((Fintype.card ι).factorial : ℝ))) := by
  let m := Fintype.card ι
  have h₀ : ∀ᶠ n : ℕ in atTop, ((n:ℝ)^m / (m.factorial:ℝ)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have := Nat.factorial_pos m
    positivity
  have h := ((isEquivalent_iff_tendsto_one h₀).mp (isEquivalent_choose m)).comp
    (tendsto_add_atTop_nat (r+m))
  have ht := ((tendsto_natCast_div_add_atTop ((r+m:ℕ) : ℝ)).inv₀ one_ne_zero).pow m
  have hp := (h.mul ht).div_const (m.factorial : ℝ)
  rw [inv_one, one_pow, mul_one] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Pi.div_apply,ordinary,← Nat.add_assoc, m]
  have hf := Nat.factorial_pos (Fintype.card ι)
  push_cast
  simp only [inv_div, div_pow, ← add_assoc]
  field_simp

/-- Volume after multiplying by the elementary cell volume. Any fixed
translation of the degree cut-off has the same leading coefficient. -/
theorem volume (w : ι → ℕ) (hw : ∀ i, 0 < w i) (r : ℕ) :
    Tendsto (fun N : ℕ => ((count w (N+r) * ∏ i, w i : ℕ) : ℝ) / (N:ℝ)^Fintype.card ι)
      atTop (𝓝 (1 / ((Fintype.card ι).factorial : ℝ))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ordinary_limit r)
    (ordinary_limit (r + ∑ i, w i)) ?_ ?_
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (boxes w hw (n+r)).1) (by positivity)
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw [← Nat.add_assoc]; exact (boxes w hw (n+r)).2))
      (by positivity)

end AlgebraicLifting.Core.Simplex
