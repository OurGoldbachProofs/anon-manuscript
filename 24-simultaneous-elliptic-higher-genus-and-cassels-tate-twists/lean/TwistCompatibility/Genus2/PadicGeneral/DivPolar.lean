import TwistCompatibility.Genus2.PadicGeneral.DivImage
import TwistCompatibility.Genus2.PadicGeneral.DivReduce

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

variable {l : ℚ_[p][X]} {z z' : Fin 5 → SC}

theorem closed_entry (hd : d ≠ 0) (hn : u.natDegree = 2) (ha : ∀ a, eval a u ≠ 0)
    (r : Fin 5 → ℚ_[p]) (i : Fin 5) : descent r d u i = cl (eval (r i) u) := by
  rw [descent,regular,ite_eq_right (ha _),hn,cl_mul (pow_ne_zero _ (neg_ne_zero.mpr hd)) (ha _),
    cl_square (pow_ne_zero _ (neg_ne_zero.mpr hd)) (IsSquare.sq _),zero_add]

/-- The test abscissa need not lift to a point. The defect is a single symbol. -/
theorem contact (hp : p ≠ 2) (hd : d ≠ 0)
    (hu : u.Monic) (hn : u.natDegree = 2) (h : u ∣ v^2 - polynomial r d)
    (ha : ∀ a, eval a u ≠ 0) (hz : ∀ i, mark (x-r i) (z i)) :
    pairing (bit (-1 : ZMod p)) (descent r d u) z =
      symbol (bit (-1 : ZMod p)) (cl (eval x u)) (cl d + ∑ i, z i) := by
  let e := bit (-1 : ZMod p)
  have ht (i : Fin 5) : eta (offset u x (r i)) =
      symbol e (cl (eval x u)) (z i) + symbol e (descent r d u i) (z i) := by
    have hm : mark (offset u x (r i)).re (z i) := by rw [offset_value]; exact hz i
    have hs : mark (offset u x (r i)).im 0 := by
      rw [offset_value]
      exact fun _ => (cl_square one_ne_zero IsSquare.one).symm
    have he : (offset u x (r i)).norm ≠ 0 := by rw [offset_norm hu hn]; exact ha _
    rw [eta_mark (ha x) he hm hs,add_zero,offset_norm hu hn,closed_entry hd hn ha]
  have he := character_square hp hd hu hn h ha x
  have hs : symbol e (cl (eval x u)) (∑ i, z i) =
      ∑ i, symbol e (cl (eval x u)) (z i) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,sym_right]
  simp_rw [ht] at he
  rw [Finset.sum_add_distrib,← hs,← add_assoc,CharTwo.add_eq_zero] at he
  rw [sym_right]
  exact he.symm

theorem mark_gap (hp : p ≠ 2) {a : SC} (hm : mark (x-y) a) :
    symbol (bit (-1 : ZMod p)) (cl x) (cl y) =
      symbol (bit (-1 : ZMod p)) (cl x) (cl (-1 : ℚ_[p]) + a) +
      symbol (bit (-1 : ZMod p)) (cl y) a := by
  by_cases he : x = y
  · subst y
    have h : ∀ (e : 𝔽) (b c : SC),
        symbol e b b = symbol e b ((0,e)+c) + symbol e b c := by decide +kernel
    rw [mn]
    exact h _ _ _
  have hn := sub_ne_zero.mpr he
  rw [hm hn,← cl_neg hn,neg_sub]
  exact symbol_gap hp he (marked_class _) (marked_class _)

theorem gap_pair (hp : p ≠ 2) (hd : d ≠ 0)
    (hn : u.natDegree = 2) (hm : w.natDegree = 2)
    (ha : ∀ a, eval a u ≠ 0) (hb : ∀ a, eval a w ≠ 0)
    (hu : ∑ i, descent r d u i = 0) (hw : ∑ i, descent r d w i = 0)
    (b : SC) (f : Fin 5 → SC)
    (hf : ∀ i, mark (eval (r i) u - eval (r i) w) (b + f i)) :
    pairing (bit (-1 : ZMod p)) (descent r d u) (descent r d w) =
      pairing (bit (-1 : ZMod p)) (descent r d u) f +
      pairing (bit (-1 : ZMod p)) (descent r d w) f := by
  let e := bit (-1 : ZMod p)
  have ht (i : Fin 5) : symbol e (descent r d u i) (descent r d w i) =
      symbol e (descent r d u i) (cl (-1 : ℚ_[p]) + b + f i) +
      symbol e (descent r d w i) (b + f i) := by
    rw [closed_entry hd hn ha,closed_entry hd hm hb,add_assoc]
    exact mark_gap hp (hf i)
  dsimp [e] at ht
  simp only [pairing,ht,sym_right,Finset.sum_add_distrib,
    (sym_zero _ _ hu).1,(sym_zero _ _ hw).1,zero_add]

theorem nonsplit_pair (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (hu : Reduced r d u v) (hw : Reduced r d w l) (hs : ¬ u.Splits) (ht : ¬ w.Splits) :
    pairing (bit (-1 : ZMod p)) (descent r d u) (descent r d w) = 0 := by
  obtain ⟨hn,ha⟩ := nonsplit_quad hu hs
  obtain ⟨hm,hb⟩ := nonsplit_quad hw ht
  have h := gap_pair hp hd hn hm ha hb (zero_sum hr hd hu.1 hu.2.2.2)
    (zero_sum hr hd hw.1 hw.2.2.2)
  by_cases he : w.coeff 1 = u.coeff 1
  · have hg (i : Fin 5) :
        mark (eval (r i) u - eval (r i) w) (cl (u.coeff 0-w.coeff 0)+0) := by
      rw [quadratic_value hu.1 hn,quadratic_value hw.1 hm,he,add_sub_add_right_eq_sub,
        add_sub_add_right_eq_sub,add_zero]
      exact marked_class _
    rw [h _ (fun _ => 0) hg]
    simp [pairing,symbol]
  let b := w.coeff 1 - u.coeff 1
  let a := (u.coeff 0 - w.coeff 0) / b
  have h0 : b ≠ 0 := sub_ne_zero.mpr he
  have hg (y : ℚ_[p]) : eval y u - eval y w = b*(a-y) := by
    rw [quadratic_value hu.1 hn,quadratic_value hw.1 hm,mul_sub]
    unfold a
    rw [mul_div_cancel₀ _ h0]
    unfold b
    ring
  have heq : eval a u = eval a w := sub_eq_zero.mp (by rw [hg,sub_self,mul_zero])
  have hk (i : Fin 5) :
      mark (eval (r i) u - eval (r i) w) (cl b + cl (a-r i)) := by
    rw [hg]
    exact mark_mul (marked_class _) (marked_class _)
  have hz (i : Fin 5) : mark (a-r i) (cl (a-r i)) := marked_class _
  rw [h _ (fun i => cl (a-r i)) hk,contact hp hd hu.1 hn hu.2.2.2 ha hz,
    contact hp hd hw.1 hm hw.2.2.2 hb hz,heq,CharTwo.add_self_eq_zero]

theorem isotropic (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (hz : z ∈ divisorSpan r d) (hw : z' ∈ divisorSpan r d) :
    pairing (bit (-1 : ZMod p)) z z' = 0 := by
  obtain ⟨u,v,hu,rfl⟩ := (represented_iff hr hd).mpr hz
  obtain ⟨w,l,hl,rfl⟩ := (represented_iff hr hd).mpr hw
  by_cases hs : u.Splits
  · rw [symm]
    exact divisor_pair hp hr hd hw (split_mem hr hd hu.1 hu.2.2.2 hs)
  by_cases ht : w.Splits
  · exact divisor_pair hp hr hd hz (split_mem hr hd hl.1 hl.2.2.2 ht)
  exact nonsplit_pair hp hr hd hu hl hs ht

end TwistCompatibility.Genus2.PadicGeneral.Mumford
