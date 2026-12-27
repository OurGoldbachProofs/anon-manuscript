module
public import DualSmaleMeanValue.DsmDiagonal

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

/-- Real-part minimum principle with a single allowed boundary point. -/
lemma strict_disk (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hedge : ∀ x : ℂ, ‖x‖ = 1 → x ≠ 1 → 1 < (f x).re)
    (h1 : (f 1).re = 1) (z : ℂ) (hz : ‖z‖ ≤ 1) (he : z ≠ 1) : 1 < (f z).re := by
  rcases hz.eq_or_lt with h | h
  · exact hedge _ h he
  let F (x : ℂ) := Complex.exp (-(f x))
  have hd : Differentiable ℂ F := Complex.differentiable_exp.comp hf.neg
  have bound (x : ℂ) (hx : x ∈ frontier (ball (0:ℂ) 1)) :
      ‖F x‖ ≤ Real.exp (-1) := by
    have hx' := frontier_ball_subset_sphere hx
    rw [mem_sphere, dist_zero_right] at hx'
    simp only [F, Complex.norm_exp, neg_re, Real.exp_le_exp, neg_le_neg_iff]
    by_cases e : x = 1
    · exact (e ▸ h1 : (f x).re = 1).ge
    · exact (hedge x hx' e).le
  have zm : z ∈ ball (0:ℂ) 1 := by simpa using h
  by_contra! hbad
  have hmax : IsMaxOn (norm ∘ F) (ball (0:ℂ) 1) z := by
    intro x hx
    exact (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
      bound (subset_closure hx)).trans (by simpa [F,Complex.norm_exp] using hbad)
  have em : (-1 : ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball (0:ℂ) one_ne_zero]
    simp
  have eq := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hd.diffContOnCl zm hmax em
  change ‖F (-1)‖ = ‖F z‖ at eq
  simp only [F, Complex.norm_exp, neg_re, Real.exp_eq_exp, neg_inj] at eq
  exact (hedge (-1) (by simp) (by norm_num)).not_ge (eq ▸ hbad)

def half (w : ℂ) := (1+w)/2

lemma diag_support {n : ℕ} (hn : 0 < n) (z : ℂ) (hz : ‖z‖ ≤ 1) (he : z ≠ 1) :
    1 < (scaled n (half z)).re := by
  have hh : Differentiable ℂ half := by unfold half; fun_prop
  apply strict_disk (fun x => scaled n (half x)) ((scaled_diff n).comp hh) _ _ z hz he
  · intro x hx hx1
    have e : (half x).re = normSq (half x) := by
      have h := Complex.sq_norm x
      rw [hx, normSq_apply] at h
      rw [normSq_apply]
      norm_num [half,div_re,div_im,normSq_apply]
      linarith
    exact diag_support_edge hn e (by unfold half; intro h; apply hx1; linear_combination 2*h)
  · have e : half 1 = 1 := by unfold half; ring
    rw [e, scaled, diag_one, one_re]

/-- A disk in reciprocal coordinates. The parameters can vary with the degree. -/
theorem disk_test {P : ℂ[X]} {n : ℕ} {z b ρ : ℂ}
    (h : Normal P (n+2)) (hn : 0 < n) (hz : Crit P z)
    (hb : b + ρ = 1) (hr : ρ ≠ 0)
    (hd : ∀ a : ℂ, Crit P a → ‖(z/a-b)/ρ‖ ≤ 1)
    (ht : ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → 1 < (scaled n (b+ρ*w)).re) :
    Sharp P (n+2) := by
  obtain ⟨s,hs,hroot,hq⟩ := h.secant hz
  rw [Nat.add_sub_cancel] at hs
  let T := s.map fun a => (z/a-b)/ρ
  have hc : T.card = n := by simp [T,hs]
  have hT : ∀ w ∈ T, ‖w‖ ≤ 1 := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hw
    exact hd a ((mem_roots h.der_ne).mp (by rw [hroot]; exact Multiset.mem_cons_of_mem ha))
  let A := (1 - C b * X : ℂ[X])
  let B := (-C ρ * X : ℂ[X])
  let L := times area (1-X)
  have el (w : ℂ) : lin A B w = 1-C (b+ρ*w)*X := by
    simp only [lin,A,B,map_add,map_mul]
    ring
  have el1 : lin A B 1 = 1-X := by rw [el,mul_one,hb,map_one,one_mul]
  have ev : L (T.map (lin A B)).prod = P.eval z / z := by
    rw [hq, times_apply]
    congr 2
    unfold factors T
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp only [Function.comp_apply, el, mul_div_cancel₀ _ hr, add_sub_cancel]
  by_cases hlarge : 1 / ((↑(n+2 : ℕ)):ℝ) < ‖P.eval z/z‖
  · exact Or.inl ⟨z,h.crit_ne hz,hz,hlarge⟩
  have hu (w : ℂ) (hw : ‖w‖ ≤ 1) (e : L (lin A B w ^ T.card) = P.eval z/z) : w = 1 := by
    by_contra he
    have hi := (ht w hw he).trans_le (re_le_norm _)
    rw [hc, times_apply, el] at e
    change diag n (b+ρ*w) = _ at e
    rw [scaled,e,norm_mul,show ‖(n:ℂ)+2‖ = (↑(n+2 : ℕ):ℝ) by
      norm_cast] at hi
    exact hlarge ((div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
  have hdv : L (B * lin A B 1 ^ (T.card-1)) ≠ 0 := by
    rw [times_apply, el1, hc, show (1-X) * (B * (1-X)^(n-1)) =
      C ρ * ((1-X) * (-X * (1-X)^(n-1))) by dsimp [B]; ring, area_scale]
    exact mul_ne_zero hr (diag_variation _)
  have hall := grace_unique A B T hT L _ ev hu hdv
  refine Or.inr ⟨_,inv_ne_zero (h.crit_ne hz),h.coincident (by omega) hz ?_⟩
  rw [hroot]
  intro a ha
  rcases Multiset.mem_cons.mp ha with ha | ha
  · exact ha
  have ha0 := h.crit_ne (z:=a) ((mem_roots h.der_ne).mp (by
    rw [hroot]; exact Multiset.mem_cons_of_mem ha))
  have hh := (div_eq_one_iff_eq hr).mp (hall _ (Multiset.mem_map.mpr ⟨a,ha,rfl⟩))
  exact ((div_eq_one_iff_eq ha0).mp (by linear_combination hh + hb : z/a = 1)).symm

theorem supporting {P : ℂ[X]} {n : ℕ} {z : ℂ}
    (h : Normal P (n+2)) (hn : 0 < n) (hz : Crit P z)
    (hd : ∀ a : ℂ, Crit P a → 1 ≤ (a/z).re) : Sharp P (n+2) := by
  apply disk_test (b:=1/2) (ρ:=1/2) h hn hz (by ring) (by norm_num)
  · intro a ha
    have zn := h.crit_ne hz
    have an := h.crit_ne ha
    have hw := hd a ha
    have hw' : 1 ≤ (z/a)⁻¹.re := by rwa [inv_div]
    rw [inv_re, le_div_iff₀ (normSq_pos.mpr (div_ne_zero zn an)), one_mul] at hw'
    rw [show (z/a-1/2)/(1/2) = z/a + z/a - 1 by ring]
    have s : ‖z/a + z/a - 1‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im]
      rw [normSq_apply] at hw'
      linarith
    nlinarith
  · intro w hw he
    rw [show 1/2+1/2*w = half w by unfold half; ring]
    exact diag_support hn w hw he

#print axioms strict_disk
#print axioms diag_support
#print axioms disk_test
#print axioms supporting

end DualSmaleMeanValue
