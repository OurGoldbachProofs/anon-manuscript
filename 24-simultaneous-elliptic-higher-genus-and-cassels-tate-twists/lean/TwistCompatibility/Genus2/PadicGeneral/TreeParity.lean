import TwistCompatibility.Genus2.PadicGeneral.TreeSpan
import TwistCompatibility.Elliptic.Padic.Hilbert

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Sampling

open Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y w : ℚ_[p]} {z : Fin 5 → SC}

/-- Only a branch depth and the next two integers are needed per ordered pair.
The next two levels use two unit classes instead of a full residue search. -/
def choices (w : ℚ_[p]) (n : ℤ) : Finset ℚ_[p] :=
  (Finset.univ.erase (0 : ZMod p)).image (digit p n) ∪
  (Finset.Icc (n+1) (n+2)).biUnion fun m =>
    ({1,w} : Finset ℚ_[p]).image fun a => (p : ℚ_[p])^m * a

def levels (r : Fin 5 → ℚ_[p]) (i : Fin 5) : Finset ℤ :=
  (Finset.univ.erase i).image fun j => (r j-r i).valuation

def compressed (r : Fin 5 → ℚ_[p]) (w : ℚ_[p]) : Finset ℚ_[p] :=
  Finset.univ.image r ∪ Finset.univ.biUnion fun i =>
    (levels r i).biUnion fun n => (choices w n).image (r i + ·)

theorem choices_count (w : ℚ_[p]) (n : ℤ) : (choices w n).card ≤ p-1+4 := by
  unfold choices
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem,ZMod.card])
  refine Finset.card_biUnion_le.trans ?_
  have ht : ({1,w} : Finset ℚ_[p]).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hk : (Finset.Icc (n+1) (n+2)).card = 2 := by rw [Int.card_Icc]; omega
  apply le_trans (b := ∑ _ ∈ Finset.Icc (n+1) (n+2), (2:ℕ))
  · exact Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans ht
  rw [Finset.sum_const,hk]
  decide

theorem compressed_count (r : Fin 5 → ℚ_[p]) (w : ℚ_[p]) :
    (compressed r w).card ≤ 5 + 20 * (p-1+4) := by
  have ht (i : Fin 5) : (levels r i).card ≤ 4 :=
    Finset.card_image_le.trans (by simp)
  have hu (i : Fin 5) :
      ((levels r i).biUnion fun n => (choices w n).image (r i + ·)).card ≤ 4 * (p-1+4) := by
    refine Finset.card_biUnion_le.trans ?_
    apply le_trans (b := ∑ _ ∈ levels r i, (p-1+4))
    · exact Finset.sum_le_sum fun n _ => Finset.card_image_le.trans (choices_count w n)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (ht i)
  unfold compressed
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa using (Finset.card_image_le (s := Finset.univ) (f := r))
  refine Finset.card_biUnion_le.trans ?_
  have hk := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc] at hk
  exact hk

theorem match_unit (hw : ‖w‖ = 1) (hc : cl w = (0,1)) (hx : x ≠ 0) :
    ∃ a ∈ ({1,w} : Finset ℚ_[p]), ‖a‖ = 1 ∧ cl a = cl (angular x : ℚ_[p]) := by
  have he := cl_unit (angular_nonzero hx)
  rw [he]
  by_cases h : bit (PadicInt.toZMod (angular x)) = 0
  · rw [h]
    exact ⟨1,by simp,norm_one,cl_square one_ne_zero IsSquare.one⟩
  rw [odd_bit h]
  exact ⟨w,by simp,hw,hc⟩

theorem match_power (p : ℕ) [Fact p.Prime] (v m : ℤ) (h : 2 ∣ v-m) :
    cl ((p : ℚ_[p])^v) = cl ((p : ℚ_[p])^m) := by
  obtain ⟨k,hk⟩ := h
  have he : v = m + (k+k) := by omega
  rw [he,zpow_add₀ prime_ne,zpow_add₀ prime_ne,← sq]
  have hn := zpow_ne_zero k (prime_ne (p := p))
  rw [cl_mul (zpow_ne_zero _ prime_ne) (pow_ne_zero _ hn),
    cl_square (pow_ne_zero _ hn) (IsSquare.sq _),add_zero]

theorem match_gap (hw : ‖w‖ = 1) (hc : cl w = (0,1)) (hx : x ≠ 0) {n : ℤ}
    (hn : n < x.valuation) :
    ∃ a ∈ choices w n, a ≠ 0 ∧ cl a = cl x ∧ n < a.valuation ∧ a.valuation ≤ x.valuation := by
  obtain ⟨b,hb,hu,he⟩ := match_unit hw hc hx
  obtain ⟨m,hm,hl,ht⟩ : ∃ m : ℤ, m ∈ Finset.Icc (n+1) (n+2) ∧ m ≤ x.valuation ∧
      2 ∣ x.valuation-m := by
    by_cases h : 2 ∣ x.valuation-(n+1)
    · exact ⟨n+1,Finset.mem_Icc.mpr (by omega),by omega,h⟩
    exact ⟨n+2,Finset.mem_Icc.mpr (by omega),by omega,by omega⟩
  have h0 := nonzero_norm hu
  have ha := mul_ne_zero (zpow_ne_zero m (prime_ne (p := p))) h0
  refine ⟨(p : ℚ_[p])^m * b,?_,ha,?_,?_⟩
  · simp only [choices,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image]
    exact .inr ⟨m,hm,b,hb,rfl⟩
  · have hy : (p : ℚ_[p])^x.valuation * (angular x : ℚ_[p]) = x :=
      mul_div_cancel₀ _ (zpow_ne_zero _ prime_ne)
    have hy' := cl_mul (zpow_ne_zero x.valuation prime_ne) (nonzero_norm (unit_norm (angular_nonzero hx)))
    rw [hy] at hy'
    rw [cl_mul (zpow_ne_zero _ prime_ne) h0,he,← match_power p _ _ ht,← hy']
  have hv : ((p : ℚ_[p])^m * b).valuation = m := by
    have h : ‖(p : ℚ_[p])^m*b‖ = (p : ℝ)^(-m) := by rw [norm_mul,hu,mul_one,Padic.norm_p_zpow]
    rw [Padic.norm_eq_zpow_neg_valuation ha] at h
    exact neg_injective ((zpow_right_strictMono₀
      (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)).injective h)
  rw [hv]
  exact ⟨(Finset.mem_Icc.mp hm).1,hl⟩

end TwistCompatibility.Genus2.PadicGeneral.Sampling
