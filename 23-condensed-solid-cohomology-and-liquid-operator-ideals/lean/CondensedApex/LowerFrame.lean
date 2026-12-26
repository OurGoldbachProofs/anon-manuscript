import CondensedApex.LowerTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Lower
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding weight
open Finset Matrix

lemma sorted (x y z w : Data) {c d f : ℝ}
    (hf : 0 ≤ f) (fc : f ≤ c) (fd : f ≤ d)
    (hx : Controlled c d f x) (hy : Controlled c d f y)
    (hz : Controlled c d f z) (hw : Controlled c d f w)
    (hr : x.r+y.r+z.r+w.r = 4+2*c)
    (hs : x.s+y.s+z.s+w.s = 4+2*d)
    (hp : x.p+y.p+z.p+w.p = 1+2*f)
    (hxy : value y ≤ value x) (hyz : value z ≤ value y) (hzw : value w ≤ value z) :
    cutoff ≤ root (value x)+root (value y)+root (value z)+root (value w) := by
  let m := x.e+y.e+z.e+w.e+g*(c+d)+g^2*f
  let n := m + inc*(c+d) + (boost^2-g^2)*f
  let h := z.r+w.r+(z.s+w.s)
  have hc := hf.trans fc
  have hd := hf.trans fd
  have lo : x.e+y.e+g*(c+d)+g^2*f ≤ m := by unfold m; linarith only [z.he,w.he]
  have mn : m ≤ n := by
    unfold n inc boost headRoot g
    linarith only [hc,hd,hf]
  have nn : 0 ≤ n := by unfold g at lo; linarith only [x.he,y.he,lo,mn,hc,hd,hf]
  have hh : 0 ≤ h := by unfold h; linarith only [z.hr,w.hr,z.hs,w.hs]
  have eq : value x+value y+value z+value w = amount+2*n := by
    unfold value amount n m inc boost headRoot g
    linarith only [hr,hs,hp]
  have hz' : 8+boost*h ≤ value z+value w := by
    unfold value h boost headRoot
    linarith only [z.he,w.he,z.hp,w.hp]
  have adj (hn : n ≤ 6) : debited (value x) n ≤ bill x + 3*(n-m) := by
    have ht := debit hx hc hd hf
      (show x.e+g*(c+d)+g^2*f ≤ m by linarith only [lo,y.he]) (mn.trans hn)
    unfold n
    linarith only [ht]
  have a (hn : n ≤ 6) : debited (value x) n ≤ base + (4+g)/2*n := by
    have ht : bill x ≤ base + (4+g)/2*m :=
      individual x.he hc hd hf x.hr x.hs hx.row hx.col hx.cap x.rel
        (by linarith only [lo,y.he]) (mn.trans hn)
    have hj := adj hn
    unfold g at ht ⊢
    linarith only [ht,hj,mn]
  apply transported hxy hyz hzw (value_ge w) eq nn hh hz' a
  all_goals
    rcases le_total (3/2) (n+h) with ht|ht
    · first
      | linarith only [ht]
      | intro hn
        have ha := a hn
        unfold g at ha ⊢
        linarith only [ha,ht,hh]
    have p : Pair x y c d f (z.r+w.r) (z.s+w.s) m :=
      ⟨hc,hd,hf,fc,fd,add_nonneg z.hr w.hr,add_nonneg z.hs w.hs,
      by linarith only [hr],by linarith only [hs],by linarith only [hp,z.hp,w.hp],
      by linarith only [hy.left,hx.right,hz.left,hw.left,z.hs,w.hs,hp,hf],
      by linarith only [hx.left,hy.right,hz.left,hw.left,z.hs,w.hs,hp,hf],
      lo,by unfold h at ht; linarith only [ht,mn]⟩
    obtain ⟨hn,hm,_⟩ := pair_bound p hx.rf hx.cf hy.rf hy.cf
    unfold h
  · linarith only [mn,hn]
  · intro hu
    unfold g at hm ⊢
    linarith only [hm,adj hu,mn]

theorem new_frame {x y : I → Vec} (hf : frame x y) :
    cutoff ≤ ∑ i, root (value (info (x i) (y i) (trace_four hf i))) := by
  let X i := info (x i) (y i) (trace_four hf i)
  let c := ((∑ i, row (x i) (y i))-4)/2
  let d := ((∑ i, row (y i) (x i))-4)/2
  let f := ((∑ i, tip (x i) (y i))-1)/2
  have hr : (∑ i, (X i).r) = 4+2*c := by unfold X info c; dsimp; ring
  have hs : (∑ i, (X i).s) = 4+2*d := by unfold X info d; dsimp; ring
  have hp : (∑ i, (X i).p) = 1+2*f := by unfold X info f; dsimp; ring
  have hq : (∑ i, tip (y i) (x i)) = 1+2*f :=
    Eq.trans (sum_congr rfl fun _ _ => mul_comm ..) hp
  have ht := frame_swap hf
  obtain ⟨hF,hc⟩ := excess hf hr hp
  have hd := (excess ht hs hq).2
  have control (i : I) : Controlled c d f (X i) := by
    refine ⟨cap hf hp i,mul_le_mul_of_nonneg_left (length_coord _ 0) (abs_nonneg _),
      (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left (length_coord _ 0) (abs_nonneg _)),
      row_cap hf hr i,row_cap ht hs i,bounded_axis hf hr (hF.trans hc) i,?_⟩
    have ha := bounded_axis ht hs (hF.trans hd) i
    rw [mul_comm (lengthV (y i))] at ha
    exact ha
  let e := Tuple.sort (fun i => -value (X i))
  have h (i j : I) (hij : i ≤ j) : value (X (e j)) ≤ value (X (e i)) :=
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -value (X i)) hij)
  rw [← Equiv.sum_comp e (fun i => (X i).r)] at hr
  rw [← Equiv.sum_comp e (fun i => (X i).s)] at hs
  rw [← Equiv.sum_comp e (fun i => (X i).p)] at hp
  change cutoff ≤ ∑ i, root (value (X i))
  rw [← Equiv.sum_comp e (fun i => root (value (X i)))]
  rw [Fin.sum_univ_four] at hr hs hp ⊢
  exact sorted _ _ _ _ hF hc hd (control (e 0)) (control (e 1)) (control (e 2)) (control (e 3))
    hr hs hp (h 0 1 (by decide)) (h 1 2 (by decide)) (h 2 3 (by decide))

def W (i : I) := if i = 0 then headRoot^2 else (1 : ℝ)
def M : Mat := Matrix.of fun i j => W i * H i j * W j
def shrink (i : I) := weight i / W i

lemma Wge (i : I) : weight i ≤ W i := by
  unfold W weight
  split <;> norm_num [headRoot,g]

lemma Wpos (i : I) : 0 < W i := (weight_pos i).trans_le (Wge _)
lemma shrink_pos (i : I) : 0 < shrink i := div_pos (weight_pos _) (Wpos _)
lemma shrink_le (i : I) : shrink i ≤ 1 := (div_le_one (Wpos _)).mpr (Wge i)

lemma norm_unscale (x : Vec) :
    lengthV (fun i => x i / W i) + boost*|x 0 / W 0| = lengthV x := by
  simp only [lengthV,Fin.sum_univ_four,abs_div,abs_of_pos (Wpos _)]
  norm_num [W,boost,headRoot]
  ring

theorem square (u v : I → Vec) (h : (∑ i, vecMulVec (u i) (v i)) = M) :
    cutoff ≤ ∑ i, root (mass (vecMulVec (u i) (v i))) := by
  let x (k i : I) := u k i / W i
  let y (k i : I) := v k i / W i
  have hf : frame x y := by
    intro i j
    have hi := Wpos i
    have hj := Wpos j
    have hk := congrArg (fun A : Mat => A i j) h
    simp only [Matrix.sum_apply,vecMulVec_apply,M,of_apply] at hk
    simp only [x,y,div_mul_div_comm,← Finset.sum_div,hk]
    field_simp
  apply (new_frame hf).trans
  refine sum_le_sum fun k _ => le_of_eq (congrArg root ?_)
  rw [mass_rank,← norm_unscale (u k),← norm_unscale (v k)]
  simp only [value,info,CondensedFrontier.Lower.row,tip,x,y]
  ring

end CondensedApex.Lower
