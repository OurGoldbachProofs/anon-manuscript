module
public import DualSmaleMeanValue.DsmSchur
public import DualSmaleMeanValue.DsmSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

open Metric

def block (k n : ℕ) (w : ℂ) := area ((1-X)^k*(1-C w*X)^n)

lemma block_zero (k : ℕ) (w : ℂ) : block k 0 w = 1/((k:ℂ)+1) := by
  rw [block,pow_zero,mul_one,eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k),
    mul_comm,area_at_one]

lemma block_next (k n : ℕ) (w : ℂ) :
    block k (n+1) w = (1-w)*block k n w + w*block (k+1) n w := by
  unfold block
  rw [← area_scale, ← area_scale, ← map_add]
  congr 1
  rw [map_sub,map_one]
  ring

lemma block_variation (k m : ℕ) :
    area ((1-X)^k * (-X * (1-X)^m)) ≠ 0 := by
  have e : (1-(X:ℂ[X]))^k * (-X * (1-X)^m) = (1-X)^(k+m+1) - (1-X)^(k+m) := by
    rw [pow_succ,pow_add]; ring
  rw [e, map_sub]
  intro he
  have h1 := area_at_one (k+m)
  have h2 := area_at_one (k+m+1)
  rw [Nat.cast_succ] at h2
  have h : (1:ℂ) = 0 := by
    linear_combination (((k+m:ℕ):ℂ)+1)*h2 - (((k+m:ℕ):ℂ)+2)*h1 -
      (((k+m:ℕ):ℂ)+1)*(((k+m:ℕ):ℂ)+2)*he
  exact one_ne_zero h

theorem repeated_test {P : ℂ[X]} {d k n : ℕ} {z : ℂ}
    (h : Normal P d) (hd : 2 ≤ d) (hkn : k+n+1 = d)
    (hz : Crit P z) (hmin : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : k ≤ rootMultiplicity z P.derivative)
    (hb : ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → 1 < ‖(d:ℂ)*block k n w‖) :
    Sharp P d := by
  classical
  rw [← count_roots,Multiset.le_count_iff_replicate_le] at hk
  obtain ⟨s,he⟩ := Multiset.le_iff_exists_add.mp hk
  have zn := h.crit_ne hz
  have ha (a : ℂ) (hm : a ∈ s) : Crit P a :=
    (mem_roots h.der_ne).mp (by rw [he]; exact Multiset.mem_add.mpr (Or.inr hm))
  let t := s.map fun a => z/a
  have hc : t.card = n := by
    have e := h.crit_card
    rw [he,Multiset.card_add,Multiset.card_replicate] at e
    rw [show t = _ from rfl,Multiset.card_map]; omega
  have ht : ∀ w ∈ t, ‖w‖ ≤ 1 := by
    intro w hw
    obtain ⟨a,h',rfl⟩ := Multiset.mem_map.mp hw
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (h.crit_ne (ha a h')))).mpr (hmin a (ha a h'))
  let L := times area ((1-X)^k)
  have ev : L (t.map (lin 1 (-X))).prod = P.eval z / z := by
    have e := area_der (P.comp (C z*X))
    rw [derivative_comp,derivative_C_mul,derivative_X,mul_one,area_scale,h.scaled,
      he,Multiset.map_add,Multiset.map_replicate,div_self zn,factors,
      Multiset.map_add,Multiset.map_replicate,map_one,one_mul, Multiset.prod_add,
      Multiset.prod_replicate,eval_comp,eval_comp,eval_mul,eval_mul,eval_C,eval_C,
      eval_X,eval_X,mul_one,mul_zero,h.zero,sub_zero] at e
    rw [eq_div_iff zn,mul_comm,times_apply]
    rw [show lin 1 (-X) = fun w => 1-C w*X by funext w; rw [lin,mul_neg,sub_eq_add_neg]]
    exact e
  by_cases hl : 1/(d:ℝ) < ‖P.eval z/z‖
  · exact Or.inl ⟨z,zn,hz,hl⟩
  have hu (w : ℂ) (hw : ‖w‖ ≤ 1) (e : L (lin 1 (-X) w ^ t.card) = P.eval z/z) :
      w = 1 := by
    by_contra hn
    have H := hb w hw hn
    rw [times_apply,lin,mul_neg,← sub_eq_add_neg,hc] at e
    rw [block,e,norm_mul,Complex.norm_natCast] at H
    exact hl ((div_lt_iff₀ (by exact_mod_cast (show 0 < d by omega))).mpr (by rwa [mul_comm]))
  have hn : L (-X * lin 1 (-X) 1 ^ (t.card-1)) ≠ 0 := by
    simpa only [L,times_apply,lin,map_one,one_mul,← sub_eq_add_neg] using
      (block_variation k (t.card-1))
  have hh := grace_unique 1 (-X) t ht L _ ev hu hn
  refine Or.inr ⟨_,inv_ne_zero zn,h.coincident hd hz ?_⟩
  rw [he]
  intro a hmem
  rcases Multiset.mem_add.mp hmem with hr | hr
  · exact (Multiset.mem_replicate.mp hr).2
  · exact ((div_eq_one_iff_eq (h.crit_ne (ha a hr))).mp
      (hh _ (Multiset.mem_map.mpr ⟨a,hr,rfl⟩))).symm

lemma annular_test {f : ℂ → ℂ} {M : ℝ} (hM : 0 < M) (hf : Differentiable ℂ f)
    (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → f z ≠ 0)
    (hedge : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → M < ‖f z‖)
    (h1 : ‖f 1‖ = M) (w : ℂ) (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) : M < ‖f w‖ := by
  rcases hw.eq_or_lt with h | h
  · exact hedge _ h hne
  have hdiff : DiffContOnCl ℂ f⁻¹ (ball (0:ℂ) 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0:ℂ) one_ne_zero]
    exact hf.differentiableOn.inv (fun z hz => h0 z (by simpa using hz))
  have bound (z : ℂ) (hz : z ∈ frontier (ball (0:ℂ) 1)) : ‖f⁻¹ z‖ ≤ M⁻¹ := by
    have he := frontier_ball_subset_sphere hz
    rw [mem_sphere,dist_zero_right] at he
    rw [Pi.inv_apply,norm_inv]
    by_cases hn : z = 1
    · rw [hn,h1]
    simpa only [one_div] using one_div_le_one_div_of_le hM (hedge z he hn).le
  by_contra! hbad
  have hm : w ∈ ball (0:ℂ) 1 := by simpa using h
  have hmax : IsMaxOn (norm ∘ f⁻¹) (ball (0:ℂ) 1) w := by
    intro x hx
    apply (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff
      bound (subset_closure hx)).trans
    simpa using one_div_le_one_div_of_le (norm_pos_iff.mpr (h0 w hw)) hbad
  have em : (-1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball (0:ℂ) one_ne_zero]; simp
  have eq := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hdiff hm hmax em
  change ‖(f (-1))⁻¹‖ = ‖(f w)⁻¹‖ at eq
  rw [norm_inv,norm_inv,inv_inj] at eq
  exact (hedge (-1) (by simp) (by norm_num)).not_ge (eq ▸ hbad)

#print axioms block_zero
#print axioms block_next
#print axioms block_variation
#print axioms repeated_test
#print axioms annular_test

end DualSmaleMeanValue
