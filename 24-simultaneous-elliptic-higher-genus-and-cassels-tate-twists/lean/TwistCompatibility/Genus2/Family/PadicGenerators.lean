import TwistCompatibility.Genus2.Family.PadicRule

noncomputable section
namespace TwistCompatibility.Genus2.Family.PadicH
open Elliptic.Odd
open Elliptic.Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {h l x : ℚ_[p]} {A D : Bool → SC}

def choose (i : Bool) (a o : SC) (j : Bool) := if j = i then a else o

def chart (l : ℚ_[p]) (i : Bool) (a : SC) : Fiber 2 :=
  let o := cl l + cl (2*s p i)
  row (choose i a o) (choose i (a+(0,t l i)) o)

theorem chart_total (i : Bool) (a o u : SC) :
    total (choose i a o) (choose i (a+u) o) = u := by
  cases i <;> simp [total,choose,← add_assoc,twice]

theorem witness (B : Collision h l) (i : Bool) (a : SC) {y : ℚ_[p]}
    (hy : ‖y‖ < 1) (ha : y ≠ 0 → a = cl l + cl y)
    (hb : y ≠ w h i → a+(0,t l i) = cl l + cl (y-w h i)) : chart l i a ∈ image h l := by
  let x := y+s p i
  have hxy : x-s p i = y := add_sub_cancel_right _ _
  have hx : ‖x-s p i‖ < 1 := hxy ▸ hy
  obtain ⟨hu,hv⟩ := away B i hx
  apply of_factors B (x := x)
  refine ⟨fun _ => ?_,?_,?_⟩
  · rw [chart_total,near_class B.odd (s_norm p i) hx,center B]
  · intro j hj
    by_cases he : j = i
    · subst j
      rw [choose,ite_eq_left rfl,hxy,ha (hxy ▸ sub_ne_zero.mpr hj)]
    have ht : j = !i := by revert he; cases i <;> cases j <;> decide
    rw [choose,ite_eq_right he,ht,hv]
  intro j hj
  by_cases he : j = i
  · subst j
    rw [← sub_ne_zero,translate,hxy] at hj
    rw [choose,ite_eq_left rfl,translate,hxy,hb (sub_ne_zero.mp hj)]
  have ht : j = !i := by revert he; cases i <;> cases j <;> decide
  rw [choose,ite_eq_right he,ht,translate,dominates B.odd
    ((gap_norm h (!i)).trans_lt (B.close.trans_eq hu.symm)),hv]

theorem root (B : Collision h l) (i : Bool) : chart l i (cl l+cl (w h i)) ∈ image h l :=
  witness B i _ ((gap_norm h i).trans_lt B.close) (fun _ => rfl) (fun e => (e rfl).elim)

/-- For a nonsplit pair choose v = -z², where 1 + z² is a nonsquare.
Then v is a nonsquare and v - 1 is a square. -/
theorem ratio (B : Collision h l) :
    ∃ v : ℚ_[p], ‖v‖ = 1 ∧ v ≠ 1 ∧ cl v = (0,1) ∧ cl (v-1) = 0 := by
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ringChar.eq (ZMod p) p]; exact B.odd)
  obtain ⟨z,hz⟩ := nonsquare_translate ha (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  let u : ℤ_[p] := z.val
  have he : PadicInt.toZMod u = z := by simp [u]
  have hu := unit_norm (x := u) (he ▸ hn)
  have ht : ¬ IsSquare (PadicInt.toZMod (1+u^2)) := by rw [map_add,map_pow,map_one,he]; exact hz
  have hv := nz_of_ns ht
  have hw : cl (1+(u : ℚ_[p])^2) = (0,1) := by
    rw [← PadicInt.coe_pow,← PadicInt.coe_one,← PadicInt.coe_add,cl_unit hv,bit_one ht]
  have hk : 1+(u : ℚ_[p])^2 ≠ 0 := by
    rw [← PadicInt.coe_pow,← PadicInt.coe_one,← PadicInt.coe_add]
    exact nonzero_norm (unit_norm hv)
  refine ⟨-((u : ℚ_[p])^2),by rw [norm_neg,norm_pow,hu,one_pow],?_,?_,?_⟩
  · intro hq
    exact hk (by linear_combination -hq)
  · have hs := pow_ne_zero 2 (nonzero_norm hu)
    rw [cl_neg hs,B.minus,cl_square hs (IsSquare.sq _),add_zero]
  rw [show -((u : ℚ_[p])^2)-1 = -(1+(u : ℚ_[p])^2) by ring,cl_neg hk,B.minus,hw,twice]


theorem companion (B : Collision h l) (i : Bool) :
    chart l i (cl l+cl (w h i)+(0,1)) ∈ image h l := by
  by_cases ht : t l i = 0
  · apply witness B i _ (y := 0) (by simp) (fun hn => (hn rfl).elim)
    intro _
    rw [ht,show ((0,0) : SC) = 0 by rfl,add_zero,zero_sub,cl_neg (gap_ne B i),B.minus]
    abel
  obtain ⟨v,hv,hn,hu,hw⟩ := ratio B
  have hq : ‖w h i*v‖ < 1 := by rw [norm_mul,hv,mul_one,gap_norm]; exact B.close
  apply witness B i _ hq
  · intro _
    rw [cl_mul (gap_ne B i) (nonzero_norm hv),hu,add_assoc]
  intro _
  rw [odd_bit ht,add_assoc,twice,add_zero,show w h i*v-w h i = w h i*(v-1) by ring,
    cl_mul (gap_ne B i) (sub_ne_zero.mpr hn),hw,add_zero]

theorem split_valuation (B : Collision h l) (i : Bool) (hi : t l i = 0) :
    ∃ a : SC, a.1 = 1 ∧ chart l i a ∈ image h l := by
  by_cases hd : depth h = 0
  · have ht := depth_gap (gap_ne B i) ((gap_norm h i).trans_lt B.close)
      ((parity_same (gap_norm h i)).trans hd)
    refine ⟨cl l + cl (p : ℚ_[p]),?_,?_⟩
    · rw [Prod.fst_add,parity_zero B.unit,cl_prime,zero_add]
    apply witness B i _ (Padic.norm_p_lt_one (p := p)) (fun _ => rfl)
    intro _
    rw [hi,show ((0,0) : SC) = 0 by rfl,add_zero,dominates B.odd ht]
  refine ⟨_,?_,root B i⟩
  rw [Prod.fst_add,parity_zero B.unit,zero_add,parity_same (gap_norm h i)]
  exact odd_bit hd

theorem adjust (l : ℚ_[p]) (i : Bool) (a : SC) :
    chart l i a + chart l i (a+(0,1)) = ![(0 : V),branch i] := by
  ext k j
  fin_cases k <;> fin_cases j <;> cases i <;>
    simp [chart,row,chart_total,choose,branch,generators,CharTwo.add_self_eq_zero] <;> grind

theorem line (B : Collision h l) (i : Bool) : ![(0 : V),branch i] ∈ image h l := by
  rw [← adjust l i (cl l+cl (w h i))]
  exact Submodule.add_mem _ (root B i) (companion B i)

theorem split_row (l : ℚ_[p]) (i : Bool) (hi : t l i = 0) (a : SC) (ha : a.1 = 1) :
    coordinate i (chart l i a 0) = 1 ∧ chart l i a 1 2 = 0 := by
  cases i <;> simp [chart,row,chart_total,choose,coordinate,hi,ha]

theorem other_row (B : Collision h l) (i : Bool) (hi : t l i = 0) (a : SC) :
    coordinate i (chart l (!i) a 0) = 0 ∧ chart l (!i) a 1 2 = 1 := by
  have he : (cl (2*s p (!i))).1 = 0 := parity_zero (by rw [norm_mul,two_norm B.odd,s_norm,one_mul])
  have ht := opposite B i
  rw [hi,add_zero] at ht
  cases i <;> simp only [Bool.not_false,Bool.not_true] at ht he ⊢ <;>
    simp [chart,row,chart_total,choose,coordinate,parity_zero B.unit,ht,he]


theorem flat (B : Collision h l) (i : Bool) (n u v : 𝔽) :
    params i n ![u,v,0,0] ∈ image h l := by
  have he : params i n ![u,v,0,0] =
      u • ![(0 : V),branch false] + v • ![(0 : V),branch true] := by
    ext k j
    fin_cases k <;> fin_cases j <;> cases i <;>
      simp [params,assemble,branch,generators]
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ u (line B false))
    (Submodule.smul_mem _ v (line B true))

theorem axes (B : Collision h l) (i : Bool) (hi : t l i = 0) {z : Fiber 2}
    (hz : z ∈ image h l) :
    params i (depth h) ![0,0,coordinate i (z 0),z 1 2] ∈ image h l := by
  have he : params i (depth h) (recover i z) = z := by
    obtain ⟨y,hy⟩ := upper B i hi hz
    rw [← hy,params_left]
  rw [show (![0,0,coordinate i (z 0),z 1 2] : V) = recover i z + ![z 1 1,z 1 3,0,0] by
      ext j; fin_cases j <;> simp [recover,CharTwo.add_self_eq_zero],map_add,he]
  exact Submodule.add_mem _ hz (flat B _ _ _ _)

theorem exact_image (B : Collision h l) (i : Bool) (hi : t l i = 0) :
    image h l = doublePair i (depth h) := by
  apply le_antisymm (upper B i hi)
  obtain ⟨a,ha,hh⟩ := split_valuation B i hi
  have hx := axes B i hi hh
  rw [(split_row l i hi a ha).1,(split_row l i hi a ha).2] at hx
  have hy := axes B i hi (root B (!i))
  rw [(other_row B i hi _).1,(other_row B i hi _).2] at hy
  rintro _ ⟨z,rfl⟩
  have he : z = ![z 0,z 1,0,0] + z 2 • ![0,0,1,0] + z 3 • ![0,0,0,1] := by
    ext j
    fin_cases j <;> simp
  rw [he,map_add,map_add,map_smul,map_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (flat B _ _ _ _)
    (Submodule.smul_mem _ _ hx)) (Submodule.smul_mem _ _ hy)

end TwistCompatibility.Genus2.Family.PadicH
