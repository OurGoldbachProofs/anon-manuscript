import CondensedDeepExt.C3Change

/-! The exact rectangular rank law over a prime field. -/

noncomputable section
namespace CondensedDeepExt.C3RankLaw

open CondensedDeep.Grass Finset Module
open scoped Classical

def prob (q m n d : ℕ) : ℝ :=
  framePrice q m d * framePrice q n d / framePrice q d d / (q:ℝ)^(m*n)

variable {q m n d : ℕ}

lemma frame_zero (hd : m < d) (q : ℕ) : framePrice q m d = 0 :=
  prod_eq_zero (mem_range.mpr hd) (sub_self _)

theorem prob_zero (_hq : 11 ≤ q) (hd : m < d ∨ n < d) : prob q m n d = 0 := by
  rcases hd with h | h <;> simp [prob,frame_zero h]

theorem nonneg (hq : 11 ≤ q) (hd : d ≤ m) (hd' : d ≤ n) : 0 ≤ prob q m n d := by
  have h : 3 ≤ q := by omega
  exact div_nonneg (div_nonneg (mul_nonneg (framePrice_pos h hd).le
    (framePrice_pos h hd').le) (framePrice_pos h le_rfl).le) (by positivity)

lemma frame_upper (hq : 11 ≤ q) (hd : d ≤ m) :
    framePrice q m d ≤ (q:ℝ)^(m*d) := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  rw [pow_mul,show ((q:ℝ)^m)^d = ∏ _ ∈ range d, (q:ℝ)^m by simp]
  exact prod_le_prod₀ (fun _ hi => sub_nonneg.mpr
    (pow_le_pow_right₀ h ((mem_range.mp hi).le.trans hd))) (fun _ _ => sub_le_self _ (by positivity))

lemma frame_lower (hq : 11 ≤ q) (d : ℕ) : (q:ℝ)^(d*d) ≤ 2 * framePrice q d d := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  have hp : 0 < (q:ℝ) := by linarith
  have hsum (k : ℕ) : 2 * (∑ i ∈ range k, (q:ℝ)^i) ≤ (q:ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [ih,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q:ℝ)^k)]
  have aux (k : ℕ) (hk : k ≤ d) :
      ((q:ℝ)^d - ∑ i ∈ range k, (q:ℝ)^i) * ((q:ℝ)^d)^k ≤ (q:ℝ)^d * framePrice q d k := by
    induction k with
    | zero => simp [framePrice]
    | succ k ih =>
      have hk' : k ≤ d := by omega
      have ht := sub_nonneg.mpr (pow_le_pow_right₀
        (show (1:ℝ) ≤ q by linarith) hk')
      rw [sum_range_succ,pow_succ _ k,framePrice,prod_range_succ,← mul_assoc ((q:ℝ)^d)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hk') ht)
      have hv := mul_nonneg
        (by positivity : (0:ℝ) ≤ ∑ i ∈ range k, (q:ℝ)^i)
        (by positivity : (0:ℝ) ≤ (q:ℝ)^k * ((q:ℝ)^d)^k)
      linarith only [hv]
  rw [pow_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (q:ℝ)^d by positivity)
  linarith only [aux d le_rfl,mul_le_mul_of_nonneg_right (hsum d)
    (by positivity : 0 ≤ ((q:ℝ)^d)^d)]

theorem full (hq : 11 ≤ q) (m : ℕ) : 1/2 ≤ prob q m m m := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hf := framePrice_pos (by omega : 3 ≤ q) (le_refl m)
  rw [prob,mul_div_cancel_right₀ _ hf.ne',le_div_iff₀ (by positivity)]
  linarith only [frame_lower hq m]

theorem upper (hq : 11 ≤ q) (hd : d ≤ m) (hd' : d ≤ n) :
    prob q m n d ≤ 2/(q:ℝ)^((m-d)*(n-d)) := by
  have h : 3 ≤ q := by omega
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hf := framePrice_pos h (le_refl d)
  have he : m*d + n*d + (m-d)*(n-d) = d*d + m*n := by
    zify [hd,hd']
    ring
  rw [prob,div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ hf]
  calc
    _ ≤ (q:ℝ)^(m*d) * (q:ℝ)^(n*d) * (q:ℝ)^((m-d)*(n-d)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (frame_upper hq hd) (frame_upper hq hd')
        (framePrice_pos h hd').le (by positivity)) (by positivity)
    _ = (q:ℝ)^(d*d) * (q:ℝ)^(m*n) := by rw [← pow_add,← pow_add,he,pow_add]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (frame_lower hq d) (by positivity)).trans_eq
      (by ring)

lemma frame_complement (hq : 11 ≤ q) (hd : d ≤ m) :
    framePrice q m (m-d) / framePrice q (m-d) (m-d) =
      framePrice q m d / framePrice q d d := by
  have h := C3Change.dual hq hd hd
  have hq' : 3 ≤ q := by omega
  rw [framePrice_flag hq',framePrice_flag hq'] at h
  simpa only [inv_div] using (congrArg Inv.inv h).symm

variable [Fact q.Prime] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod q) X] [Module (ZMod q) Y] [Fintype X] [Fintype Y]

lemma injection_card (hx : finrank (ZMod q) X = d) (hy : finrank (ZMod q) Y = n) :
    (Nat.card {f : X →ₗ[ZMod q] Y // Function.Injective f} : ℝ) = framePrice q n d := by
  let b := finBasisOfFinrankEq (ZMod q) X hx
  let E := b.constr (ZMod q) (M' := Y)
  have hi (v : Fin d → Y) : LinearIndependent (ZMod q) v ↔ Function.Injective (E v) := by
    refine ⟨b.injective_constr_of_linearIndependent,fun h => ?_⟩
    have h' := b.linearIndependent.map' (E v) (LinearMap.ker_eq_bot.mpr h)
    simpa only [E,Function.comp_def,Basis.constr_basis] using h'
  exact (congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr
    (Equiv.subtypeEquiv E.toEquiv hi))).symm.trans (framePrice_card hy d)

/-- Partition rank-d maps by their kernel, then count injections of the quotient. -/
lemma rank_card (hx : finrank (ZMod q) X = m) (hy : finrank (ZMod q) Y = n)
    (hd : d ≤ m) :
    (Nat.card {f : X →ₗ[ZMod q] Y // finrank (ZMod q) (LinearMap.range f) = d} : ℝ) =
      Fintype.card (Spaces q X (m-d)) * framePrice q n d := by
  let R := {f : X →ₗ[ZMod q] Y // finrank (ZMod q) (LinearMap.range f) = d}
  let T (W : Spaces q X (m-d)) := {g : (X ⧸ W.val) →ₗ[ZMod q] Y // Function.Injective g}
  let (W : Spaces q X (m-d)) : Finite ((X ⧸ W.val) →ₗ[ZMod q] Y) := hom_finite (q := q) _ _
  have hk (W : Spaces q X (m-d)) (g : T W) : (g.val.comp W.val.mkQ).ker = W.val := by
    rw [LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr g.property,Submodule.comap_bot,Submodule.ker_mkQ]
  have hr (W : Spaces q X (m-d)) (g : T W) :
      finrank (ZMod q) (LinearMap.range (g.val.comp W.val.mkQ)) = d := by
    have h := (g.val.comp W.val.mkQ).finrank_range_add_finrank_ker
    rw [hk,W.property,hx] at h
    omega
  let read (v : Σ W, T W) : R := ⟨v.2.val.comp v.1.val.mkQ,hr _ _⟩
  have hinj : Function.Injective read := by
    rintro ⟨W,g⟩ ⟨Z,f⟩ h
    have he : g.val.comp W.val.mkQ = f.val.comp Z.val.mkQ := congrArg Subtype.val h
    have hw : W = Z := Subtype.ext ((hk W g).symm.trans
      ((congrArg LinearMap.ker he).trans (hk Z f)))
    subst Z
    refine congrArg (Sigma.mk W) (Subtype.ext (LinearMap.ext (fun z => ?_)))
    obtain ⟨x,rfl⟩ := W.val.mkQ_surjective z
    exact DFunLike.congr_fun he x
  have hsurj : Function.Surjective read := by
    intro f
    have h := f.val.finrank_range_add_finrank_ker
    rw [f.property,hx] at h
    let W : Spaces q X (m-d) := ⟨f.val.ker,by omega⟩
    let g : T W := ⟨f.val.ker.liftQ f.val le_rfl,LinearMap.ker_eq_bot.mp
      (f.val.ker.ker_liftQ_eq_bot _ le_rfl le_rfl)⟩
    exact ⟨⟨W,g⟩,Subtype.ext (f.val.ker.liftQ_mkQ f.val le_rfl)⟩
  have number (W : Spaces q X (m-d)) : (Nat.card (T W) : ℝ) = framePrice q n d := by
    have h := W.val.finrank_quotient_add_finrank
    rw [W.property,hx] at h
    exact injection_card (q := q) (X := X ⧸ W.val) (by omega) hy
  rw [← Nat.card_congr (Equiv.ofBijective read ⟨hinj,hsurj⟩),Nat.card_sigma,Nat.cast_sum]
  simp only [number,sum_const,card_univ,nsmul_eq_mul]

theorem law (hq : 11 ≤ q) (hX : finrank (ZMod q) X = m) (hY : finrank (ZMod q) Y = n)
    (hd : d ≤ m) (_hd' : d ≤ n) :
    (Nat.card {f : X →ₗ[ZMod q] Y // finrank (ZMod q) (LinearMap.range f) = d} : ℝ) /
      Nat.card (X →ₗ[ZMod q] Y) = prob q m n d := by
  have h := spaces_card hX (m-d)
  have hp := framePrice_pos (by omega : 3 ≤ q) (le_refl (m-d))
  have hs := (eq_div_iff hp.ne').mpr h
  rw [rank_card hX hY hd,hs,frame_complement hq hd,div_mul_eq_mul_div,
    Module.natCard_eq_pow_finrank (K := ZMod q),finrank_linearMap,hX,hY,
    Nat.card_eq_fintype_card,ZMod.card,Nat.cast_pow]
  rfl

theorem total (hq : 11 ≤ q) (m n : ℕ) :
    ∑ d ∈ range (min m n+1), prob q m n d = 1 := by
  let U := Fin m → ZMod q
  let V := Fin n → ZMod q
  let T := U →ₗ[ZMod q] V
  let _ : Finite T := hom_finite (q := q) U V
  let _ : Fintype T := Fintype.ofFinite T
  have hu : finrank (ZMod q) U = m := by simp [U]
  have hv : finrank (ZMod q) V = n := by simp [V]
  let rank (f : T) := finrank (ZMod q) (LinearMap.range f)
  have hr (f : T) (_ : f ∈ univ) : rank f ∈ range (min m n+1) := by
    have h := f.finrank_range_add_finrank_ker
    rw [hu] at h
    exact mem_range.mpr (Nat.lt_succ_of_le (le_min (by unfold rank; omega)
      (f.range.finrank_le.trans_eq hv)))
  have he (d : ℕ) (hd : d ∈ range (min m n+1)) :
      prob q m n d = (∑ f ∈ univ.filter (fun f : T => rank f = d), (1:ℝ)) / Fintype.card T := by
    obtain ⟨hm,hn⟩ := le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp hd))
    rw [← law hq hu hv hm hn]
    change (Nat.card {f : T // rank f = d} : ℝ) / Nat.card T = _
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,
      sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl he,← sum_div,sum_fiberwise_of_maps_to hr, sum_const,card_univ,
    nsmul_eq_mul,mul_one,div_self (by positivity)]

end CondensedDeepExt.C3RankLaw
