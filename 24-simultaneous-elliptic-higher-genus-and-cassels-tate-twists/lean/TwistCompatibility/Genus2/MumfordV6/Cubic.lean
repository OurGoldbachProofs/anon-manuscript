import TwistCompatibility.Elliptic.Padic.Masks
import TwistCompatibility.Genus2.PadicGeneral.DivClass

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
local notation "SC" => Elliptic.Odd.Class
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {h k z : ℚ_[p]} {a b c : SC}

def cubic (h k : ℚ_[p]) : Set (SC × SC) := {w | Hit h k w.1 w.2 (w.1+w.2)}

theorem enter (m : Hit h k a b c) : (a,b) ∈ cubic h k := by
  rw [last_eq (trace_zero m)] at m
  exact m

theorem four_from (s : Set (SC × SC)) (f : SC → SC × SC) (hf : Function.Injective f)
    (h : ∀ x, f x ∈ s) : 4 ≤ s.ncard := by
  have he : (Set.univ : Set SC).ncard = 4 := by
    rw [Set.ncard_univ,Nat.card_prod,Nat.card_zmod]
  rw [← he,← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_le_ncard (Set.image_subset_iff.mpr fun x _ => h x)

def nodeRows (d t : F) (w : SC) : SC × SC :=
  if t = 0 then (w,w)
  else if w.1 = 0 then ((0,w.2),(0,w.2)) else ((d,w.2),(d,w.2+t))

theorem unit_four (hp : p ≠ 2) (s : Cluster h k) (hk : ‖k‖ = 1) :
    4 ≤ (cubic h k).ncard := by
  rcases (s.size.trans_eq hk).eq_or_lt with he|he
  · have hg : Good h k := ⟨he,hk,s.diff.trans hk⟩
    refine four_from _ (fun w => ((0,w.1),(0,w.2))) ?_ ?_
    · intro x y hxy
      exact Prod.ext (congrArg (fun w => w.1.2) hxy) (congrArg (fun w => w.2.2) hxy)
    intro w
    exact (range_iff hp s.toDistinct).mp ((good_image hp hg).mpr ⟨twice _,rfl,rfl,rfl⟩)
  have hn : Node h k := ⟨s.left,he,hk⟩
  have ht := unit_repr (x := -k) (by rwa [norm_neg])
  let t := (cl (-k)).2
  have hi : ∀ d t x y, nodeRows d t x = nodeRows d t y → x = y := by decide +kernel
  have ha : ∀ d t w, Allowed d t (nodeRows d t w).1 (nodeRows d t w).2 := by
    unfold Allowed
    decide +kernel
  exact four_from _ (nodeRows (cl h).1 t) (fun {_ _} => hi _ _ _ _)
    fun w => (node_image hp hn ht).mpr ⟨twice _,ha _ _ w⟩

def parity (w : SC × SC) : SC := (w.1.1,w.2.1)

theorem ramified_four (s : Cluster h k) (hk : (cl k).1 = 1) :
    4 ≤ (cubic h k).ncard := by
  have h0 : ((0,0):SC) ∈ parity '' cubic h k := ⟨_,enter (zero_hit _ _),rfl⟩
  have h1 : ((1,1):SC) ∈ parity '' cubic h k := by
    refine ⟨_,enter (root_right _ _),?_⟩
    simp only [parity,hk,parity_same ((norm_sub_rev k h).trans s.diff)]
  have h2 : ((cl h).1+1,(cl h).1) ∈ parity '' cubic h k := by
    refine ⟨_,enter (root_zero _ _),?_⟩
    simp only [parity,Prod.fst_add,parity_same (norm_neg h),parity_same (norm_neg k),hk]
  have h3 : ((cl h).1,(cl h).1+1) ∈ parity '' cubic h k := by
    refine ⟨_,enter (root_left _ _),?_⟩
    simp only [parity,Prod.fst_add,parity_same s.diff,hk]
  have hu : (Set.univ : Set SC) ⊆ parity '' cubic h k := by
    intro x _
    have cases4 : ∀ (e : F) (v : SC), v = (0,0) ∨ v = (1,1) ∨ v = (e+1,e) ∨ v = (e,e+1) := by decide
    rcases cases4 (cl h).1 x with rfl|rfl|rfl|rfl <;> assumption
  have he : (Set.univ : Set SC).ncard = 4 := by rw [Set.ncard_univ,Nat.card_prod,Nat.card_zmod]
  exact he.symm.le.trans ((Set.ncard_le_ncard hu).trans (Set.ncard_image_le (Set.toFinite _)))

theorem scaled_hit (hz : z ≠ 0) (m : Hit h k a b c) :
    Hit (z^2*h) (z^2*k) a b c := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,ht,ha,hb,hc⟩
  · exact zero_hit _ _
  have hs {w : ℚ_[p]} (hw : w ≠ 0) : cl (z^2*w) = cl w := by
    rw [cl_mul (pow_ne_zero 2 hz) hw,cl_square (pow_ne_zero 2 hz) (IsSquare.sq _),zero_add]
  refine Or.inr ⟨z^2*x,ht,?_,?_,?_⟩
  · intro hn
    rw [hs (right_ne_zero_of_mul hn)]
    exact ha (right_ne_zero_of_mul hn)
  · intro hn
    have hn' := mt (congrArg (z^2 * ·)) hn
    rw [← mul_sub,hs (sub_ne_zero.mpr hn')]
    exact hb hn'
  intro hn
  have hn' := mt (congrArg (z^2 * ·)) hn
  rw [← mul_sub,hs (sub_ne_zero.mpr hn')]
  exact hc hn'

theorem cluster_four (hp : p ≠ 2) (s : Cluster h k) :
    4 ≤ (cubic h k).ncard := by
  by_cases hb : (cl k).1 = 0
  · change (k.valuation : F) = 0 at hb
    obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k.valuation 2).mp hb
    let z := (p:ℚ_[p]) ^ (-m)
    have hz : z ≠ 0 := zpow_ne_zero _ prime_ne
    have he : ‖z^2*k‖ = 1 := by
      have hw : z^2*k = (angular k : ℚ_[p]) := by
        change z^2*k = k/(p:ℚ_[p])^k.valuation
        rw [div_eq_mul_inv,hm,show ((2:ℕ):ℤ)*m = m+m by ring,zpow_add₀ prime_ne]
        simp only [z,zpow_neg,pow_two,mul_inv_rev,mul_comm]
      rw [hw]
      exact unit_norm (angular_nonzero s.right)
    refine (unit_four hp (twist_cluster s (pow_ne_zero 2 hz)) he).trans
      (Set.ncard_le_ncard ?_)
    intro w hw
    have ht := scaled_hit (h:=z^2*h) (k:=z^2*k) (a:=w.1) (b:=w.2) (c:=w.1+w.2)
      (inv_ne_zero hz) hw
    rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz),inv_mul_cancel_left₀ (pow_ne_zero _ hz)] at ht
  exact ramified_four s (odd_bit hb)

theorem swap_four (ht : 4 ≤ (cubic k h).ncard) : 4 ≤ (cubic h k).ncard := by
  let f : SC × SC → SC × SC := fun w => (w.1,w.1+w.2)
  have hi : Function.Injective f := by
    intro x y hxy
    obtain ⟨hx,hy⟩ := Prod.mk.inj hxy
    rw [hx] at hy
    exact Prod.ext hx (add_left_cancel hy)
  rw [← Set.ncard_image_of_injective _ hi] at ht
  apply ht.trans
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨w,hw,rfl⟩
  exact enter (swap_hit (show Hit k h w.1 w.2 (w.1+w.2) from hw))

theorem ordered_four (hp : p ≠ 2) (s : Elliptic.Odd.Distinct h k) (he : ‖h‖ ≤ ‖k‖) :
    4 ≤ (cubic h k).ncard := by
  have hle := (Elliptic.Odd.norm_sub_le h k).trans (max_le he le_rfl)
  rcases hle.eq_or_lt with ht|ht
  · exact cluster_four hp ⟨s,he,ht⟩
  have hu : ‖h‖ = ‖k‖ := he.eq_or_lt.elim id (fun e => (ht.ne
    ((norm_sub_rev h k).trans (norm_dom e))).elim)
  have hc : Cluster (k-h) (-h) := by
    refine ⟨⟨sub_ne_zero.mpr s.apart.symm,neg_ne_zero.mpr s.left,
      fun w => s.right (by linear_combination w)⟩,?_,?_⟩
    · rw [norm_sub_rev,norm_neg,hu]
      exact ht.le
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hu]
  have h₄ := swap_four (cluster_four hp hc)
  rw [← Set.ncard_image_of_injective _ Prod.swap_injective] at h₄
  apply h₄.trans
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨w,hw,rfl⟩
  exact enter (shift_hit (show Hit (-h) (k-h) w.1 w.2 (w.1+w.2) from hw))

theorem cubic_four (hp : p ≠ 2) (s : Elliptic.Odd.Distinct h k) :
    4 ≤ Set.ncard {w : Elliptic.Odd.Class × Elliptic.Odd.Class | Hit h k w.1 w.2 (w.1+w.2)} := by
  rcases le_total ‖h‖ ‖k‖ with he|he
  · exact ordered_four hp s he
  exact swap_four (ordered_four hp ⟨s.right,s.left,s.apart.symm⟩ he)

end TwistCompatibility.Genus2.MumfordV6.Tree
