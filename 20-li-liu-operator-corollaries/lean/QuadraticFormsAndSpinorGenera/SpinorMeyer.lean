import QuadraticFormsAndSpinorGenera.SpinorHensel
import QuadraticFormsAndSpinorGenera.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Meyer

open Polynomial Ternary

variable {p : ℕ} [Fact p.Prime]

theorem odd_residue (hp : p ≠ 2) {a b c : ℤ_[p]} (hb : IsUnit b) (hc : IsUnit c) :
    ∃ y z : ℤ_[p], PadicInt.toZMod (a+b*y^2+c*z^2) = 0 := by
  let f := PadicInt.toZMod (p := p)
  have h₁ : f b ≠ 0 := (IsUnit.map f hb).ne_zero
  have h₂ : f c ≠ 0 := (IsUnit.map f hc).ne_zero
  have hf : (C (f b) * X^2 + C (f a)).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt (lt_of_le_of_lt degree_C_le
      (by rw [degree_C_mul_X_pow _ h₁]; decide)),degree_C_mul_X_pow _ h₁]
    rfl
  have hg : (C (f c) * X^2).degree = 2 := by
    rw [degree_C_mul_X_pow _ h₂]
    rfl
  obtain ⟨u,v,he⟩ := FiniteField.exists_root_sum_quadratic hf hg
    (by rw [ZMod.card]; exact (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp)
  refine ⟨u.val,v.val,?_⟩
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C] at he
  simp only [map_add,map_mul,map_pow,map_natCast,ZMod.natCast_zmod_val]
  rw [add_comm (PadicInt.toZMod a)]
  exact he

theorem odd_lift (hp : p ≠ 2) {a s : ℤ_[p]} (ha : IsUnit a)
    (hs : PadicInt.toZMod (a+s) = 0) : ∃ x : ℤ_[p], x ≠ 0 ∧ a*x^2+s = 0 := by
  obtain ⟨r,hr⟩ := ha.exists_right_inv
  let t := 1-r*(a+s)
  have h : PadicInt.toZMod t = 1 := by
    unfold t
    rw [map_sub,map_mul,map_one,hs,mul_zero,sub_zero]
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,map_zero] at h
    exact zero_ne_one h
  have hn : ¬ IsUnit (1-t) := by
    rw [← mod_zero, map_sub,map_one,h,sub_self]
  obtain ⟨x,hx⟩ := root_lift (a := 1) (x := t) (by
    rw [one_pow,mul_one,PadicInt.isUnit_iff.mp (two_unit (p := p) hp),one_pow]
    exact PadicInt.not_isUnit_iff.mp hn)
  refine ⟨x,fun he ↦ ht (by rw [← hx, he]; ring),?_⟩
  rw [hx]
  unfold t
  linear_combination -(a+s)*hr

set_option synthInstance.maxHeartbeats 100000 in
theorem dyadic_residue_table :
    ∀ a b d e : ZMod (2^2), 2*a ≠ 0 → 2*b ≠ 0 → d ≠ 0 → e ≠ 0 →
      ∃ y w u : ZMod (2^2), a + b*y^2 + d*w^2 + e*u^2 = 0 := by
  decide +kernel

theorem dyadic_adjust {r c : ℤ_[2]} (hr : PadicInt.toZModPow 2 r = 0) (hc : IsUnit c) :
    ∃ z : ℤ_[2], PadicInt.toZModPow 3 (r+c*z^2)=0 := by
  have h₁ : (ZMod.castHom (show 2^2 ∣ 2^3 by decide) (ZMod (2^2)))
      (PadicInt.toZModPow 3 r) = 0 := by
    rw [ZMod.castHom_apply, PadicInt.cast_toZModPow 2 3 (by decide),hr]
  have h₂ := IsUnit.map (PadicInt.toZModPow 3) hc
  obtain ⟨v,hv⟩ := h₂.exists_right_inv
  have hh : ∀ a b k : ZMod (2^3),
      (ZMod.castHom (show 2^2 ∣ 2^3 by decide) (ZMod (2^2))) a = 0 →
      b*k=1 → a=0 ∨ a+b*2^2=0 := by decide +kernel
  rcases hh _ _ _ h₁ hv with h|h
  · exact ⟨0,by simpa using h⟩
  · exact ⟨2,by rw [map_add,map_mul,map_pow,map_ofNat]; exact h⟩

theorem dyadic_residue {a b c d e : ℤ_[2]} (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (hd : PadicInt.toZModPow 2 d ≠ 0) (he : PadicInt.toZModPow 2 e ≠ 0) :
    ∃ y z w u : ℤ_[2], PadicInt.toZModPow 3 (a+b*y^2+d*w^2+e*u^2+c*z^2) = 0 := by
  have hh (k : ℤ_[2]) (hk : IsUnit k) : 2*PadicInt.toZModPow 2 k ≠ 0 := by
    obtain ⟨j,hj⟩ := (IsUnit.map (PadicInt.toZModPow 2) hk).exists_right_inv
    intro h
    have hv := congrArg (· *j) h
    rw [mul_assoc,hj,mul_one,zero_mul] at hv
    exact (by decide +kernel : (2 : ZMod (2^2)) ≠ 0) hv
  obtain ⟨y,w,u,h⟩ := dyadic_residue_table _ _ _ _
    (hh a ha)
    (hh b hb) hd he
  have hr : PadicInt.toZModPow 2 (a+b*(y.val:ℤ_[2])^2+d*(w.val:ℤ_[2])^2+e*(u.val:ℤ_[2])^2) = 0 := by
    simp only [map_add,map_mul,map_pow,map_natCast,ZMod.natCast_zmod_val]
    exact h
  obtain ⟨z,hz⟩ := dyadic_adjust hr hc
  exact ⟨y.val,z,w.val,u.val,hz⟩

theorem dyadic_lift {a s : ℤ_[2]} (ha : IsUnit a)
    (hs : PadicInt.toZModPow 3 (a+s) = 0) : ∃ x : ℤ_[2], x ≠ 0 ∧ a*x^2+s = 0 := by
  obtain ⟨r,hr⟩ := ha.exists_right_inv
  let t := 1-r*(a+s)
  have h : PadicInt.toZModPow 3 t = 1 := by
    unfold t
    rw [map_sub,map_mul,map_one,hs,mul_zero,sub_zero]
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,map_zero] at h
    exact zero_ne_one h
  obtain ⟨x,hx⟩ := dyadic_one h
  refine ⟨x,fun he ↦ ht (by rw [← hx, he]; ring),?_⟩
  rw [hx]
  unfold t
  linear_combination -(a+s)*hr

theorem local_five {a b c d e : ℤ_[p]} (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (hd : PadicInt.toZModPow 2 d ≠ 0) (he : PadicInt.toZModPow 2 e ≠ 0) :
    ∃ x y z w u : ℤ_[p], x ≠ 0 ∧ a*x^2+b*y^2+c*z^2+d*w^2+e*u^2=0 := by
  by_cases hp : p = 2
  · subst p
    obtain ⟨y,z,w,u,h⟩ := dyadic_residue ha hb hc hd he
    obtain ⟨x,hx,hs⟩ := dyadic_lift (s := b*y^2+d*w^2+e*u^2+c*z^2) ha
      (by simpa only [add_assoc] using h)
    exact ⟨x,y,z,w,u,hx,by linear_combination hs⟩
  · obtain ⟨y,z,h⟩ := odd_residue (a := a) hp hb hc
    obtain ⟨x,hx,hs⟩ := odd_lift (s := b*y^2+c*z^2) hp ha (by rwa [← add_assoc])
    exact ⟨x,y,z,0,0,hx,by linear_combination hs⟩

theorem normalize (a : ℚ_[p]) (ha : a ≠ 0) :
    ∃ d : ℤ_[p], ∃ s : ℚ_[p], s ≠ 0 ∧ (d:ℚ_[p])=a*s^2 ∧
    PadicInt.toZModPow 2 d ≠ 0 ∧ (a.valuation % 2 = 0 → IsUnit d) := by
  let s := (p : ℚ_[p]) ^ (-(a.valuation / 2))
  have hs : s ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hv : (a*s^2).valuation = a.valuation % 2 := by
    rw [Padic.valuation_mul ha (pow_ne_zero 2 hs), Padic.valuation_pow]
    unfold s
    rw [Padic.valuation_zpow,Padic.valuation_p]
    omega
  let d : ℤ_[p] := ⟨a*s^2,(Padic.norm_le_one_iff_val_nonneg _).mpr (by omega)⟩
  have hd : (d:ℚ_[p]) ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hs)
  have hdv : (d:ℚ_[p]).valuation = a.valuation % 2 := hv
  refine ⟨d,s,hs,rfl,?_,?_⟩
  · intro h
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,
      PadicInt.mem_span_pow_iff_le_valuation d (PadicInt.coe_ne_zero.mp hd)] at h
    rw [PadicInt.valuation_coe] at hdv
    omega
  · intro h
    rw [PadicInt.isUnit_iff,PadicInt.norm_def,Padic.norm_eq_zpow_neg_valuation hd,hdv,h]
    simp

variable {ι : Type*} [Fintype ι]

theorem scale (a : ι → ℚ_[p]) (ha : ∀ i, a i ≠ 0) (hc : 5 ≤ Fintype.card ι) :
    ∃ r : ℚ_[p], r ≠ 0 ∧ 3 ≤ (Finset.univ.filter
      (fun i ↦ (r*a i).valuation % 2 = 0)).card := by
  let P := fun i ↦ (a i).valuation % 2 = 0
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ] at h
  by_cases he : 3 ≤ (Finset.univ.filter P).card
  · exact ⟨1,one_ne_zero,by simpa [P] using he⟩
  have hp : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨p,hp,le_trans (show 3 ≤ (Finset.univ.filter (fun i ↦ ¬ P i)).card by omega)
    (Finset.card_le_card ?_)⟩
  intro i hi
  obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  rw [Padic.valuation_mul hp (ha i),Padic.valuation_p]
  unfold P at hp'
  omega

omit [Fintype ι] in
theorem distinct_five [DecidableEq ι] {s : Finset ι} (hs : 3 ≤ s.card)
    {t : Finset ι} (ht : 5 ≤ t.card) :
    ∃ i j k l m : ι, i ∈ s ∧ j ∈ s ∧ k ∈ s ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      l ∉ ({i,j,k} : Finset ι) ∧ m ∉ ({i,j,k} : Finset ι) ∧ l ≠ m := by
  obtain ⟨u,hu,hc⟩ := Finset.exists_subset_card_eq hs
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := Finset.card_eq_three.mp hc
  have hl : 2 ≤ (t \ u).card := by
    have h := Finset.le_card_sdiff u t
    omega
  obtain ⟨v,hv,hc'⟩ := Finset.exists_subset_card_eq hl
  obtain ⟨l,m,hlm,hv'⟩ := Finset.card_eq_two.mp hc'
  subst u v
  exact ⟨i,j,k,l,m,hu (by simp),hu (by simp),hu (by simp),hij,hik,hjk,
    (Finset.mem_sdiff.mp (hv (by simp))).2,(Finset.mem_sdiff.mp (hv (by simp))).2,hlm⟩

theorem padic_isotropy (a : ι → ℚ_[p]) (ha : ∀ i, a i ≠ 0) (hc : 5 ≤ Fintype.card ι) :
    ∃ x : ι → ℚ_[p], x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0 := by
  classical
  obtain ⟨r,hr,h⟩ := scale a ha hc
  choose d s hs hd h₂ hu using fun i ↦ normalize (r*a i) (mul_ne_zero hr (ha i))
  obtain ⟨i,j,k,l,m,hi,hj,hk,hij,hik,hjk,hl,hm,hlm⟩ :=
    distinct_five h (t := Finset.univ) (by rwa [Finset.card_univ])
  obtain ⟨x,y,z,w,u,hx,he⟩ := local_five (hu i (Finset.mem_filter.mp hi).2)
    (hu j (Finset.mem_filter.mp hj).2) (hu k (Finset.mem_filter.mp hk).2) (h₂ l) (h₂ m)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl hm
  obtain ⟨hli,hlj,hlk⟩ := hl
  obtain ⟨hmi,hmj,hmk⟩ := hm
  let v : ι → ℚ_[p] := fun t ↦ if t=i then s i*x else if t=j then s j*y else
    if t=k then s k*z else if t=l then s l*w else if t=m then s m*u else 0
  refine ⟨v,?_,?_⟩
  · intro hv
    have hz := congrFun hv i
    exact (mul_ne_zero (hs i) (PadicInt.coe_ne_zero.mpr hx)) (by simpa [v] using hz)
  · have ht := congrArg (fun e : ℤ_[p] ↦ (e : ℚ_[p])) he
    simp only [PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_zero,hd] at ht
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j,k,l,m} : Finset ι)) (by
      intro t _ h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [v,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2])]
    rw [Finset.sum_insert (by simp [hij,hik,Ne.symm hli,Ne.symm hmi]),
      Finset.sum_insert (by simp [hjk,Ne.symm hlj,Ne.symm hmj]),
      Finset.sum_insert (by simp [Ne.symm hlk,Ne.symm hmk]),
      Finset.sum_insert (by simp [hlm]),Finset.sum_singleton]
    simp only [v,↓reduceIte,hij.symm,hik.symm,hjk.symm,hli,hlj,hlk,hmi,hmj,hmk,hlm.symm]
    apply mul_left_cancel₀ hr
    linear_combination ht

theorem indefinite (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (hc : 5 ≤ Fintype.card ι)
    (hr : ∃ x : ι → ℝ, x ≠ 0 ∧ ∑ i, (a i : ℝ) * x i ^ 2 = 0)
    (hm : Interfaces.HasseMinkowski a) :
    ∃ x : ι → ℚ, x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0 := by
  apply hm hr
  intro q _
  exact padic_isotropy _ (fun i ↦ by exact_mod_cast ha i) hc

end Meyer
end QuadraticFormsAndSpinorGenera
