import CondensedFrontier.LowerHeavy
import CondensedFrontier.LowerMajor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

structure Controlled (c d f : ℝ) (x : Data) : Prop where
  cap : x.p ≤ 1+f
  left : x.p ≤ x.r
  right : x.p ≤ x.s
  row : x.r ≤ 4+c
  col : x.s ≤ 4+d
  rf : divides x.e x.r c
  cf : divides x.e x.s d

lemma bill_ge (x : Data) : 4 ≤ bill x := charge_ge x.he x.hr x.hs x.hp

lemma ordered (x y z w : Data) {c d f : ℝ}
    (hf : 0 ≤ f) (fc : f ≤ c) (fd : f ≤ d)
    (hx : Controlled c d f x) (hy : Controlled c d f y)
    (hz : Controlled c d f z) (hw : Controlled c d f w)
    (hr : x.r+y.r+z.r+w.r = 4+2*c)
    (hs : x.s+y.s+z.s+w.s = 4+2*d)
    (hp : x.p+y.p+z.p+w.p = 1+2*f)
    (hxy : bill y ≤ bill x) (hyz : bill z ≤ bill y) (hzw : bill w ≤ bill z) :
    target ≤ root (bill x) + root (bill y) + root (bill z) + root (bill w) := by
  let n := x.e+y.e+z.e+w.e+g*(c+d)+g^2*f
  let h := z.r+w.r+(z.s+w.s)
  have hc := hf.trans fc
  have hd := hf.trans fd
  have lo : x.e+y.e+g*(c+d)+g^2*f ≤ n := by unfold n; linarith only [z.he,w.he]
  have nn : 0 ≤ n := by unfold g at lo; linarith only [x.he,y.he,lo,hc,hd,hf]
  have hh : 0 ≤ h := by unfold h; linarith only [z.hr,w.hr,z.hs,w.hs]
  have eq : bill x + bill y + bill z + bill w = total+2*n := by
    unfold bill charge total n g
    linarith only [hr,hs,hp]
  have hz' : 8+g*h ≤ bill z + bill w := by
    unfold bill charge h g
    linarith only [z.he,w.he,z.hp,w.hp]
  have a : n ≤ 6 → bill x ≤ base+(4+g)/2*n := by
    exact individual x.he hc hd hf x.hr x.hs hx.row hx.col hx.cap x.rel
      (by linarith only [lo,y.he])
  have b : 1 ≤ n+h ∧ (n ≤ 6 → bill x ≤ base+3/2*(4+g)*(n+h-1)) := by
    rcases le_total (3/2) (n+h) with ht|ht
    · refine ⟨by linarith only [ht],fun hn => ?_⟩
      have ha := a hn
      unfold base g at ha ⊢
      linarith only [ha,ht,hh]
    have p : Pair x y c d f (z.r+w.r) (z.s+w.s) n :=
      ⟨hc,hd,hf,fc,fd,add_nonneg z.hr w.hr,add_nonneg z.hs w.hs,
      by linarith only [hr],by linarith only [hs],by linarith only [hp,z.hp,w.hp],
      by linarith only [hy.left,hx.right,hz.left,hw.left,z.hs,w.hs,hp,hf],
      by linarith only [hx.left,hy.right,hz.left,hw.left,z.hs,w.hs,hp,hf],
      lo,by unfold h at ht; linarith only [ht]⟩
    obtain ⟨hn,hm,_⟩ := pair_bound p hx.rf hx.cf hy.rf hy.cf
    unfold h
    rw [← add_assoc n]
    exact ⟨hn,fun _ => hm⟩
  by_contra! he
  have pos (i : Data) : 0 < bill i := lt_of_lt_of_le (by norm_num) (bill_ge i)
  have hg := gaps (pos x) (pos y) (pos z) (pos w) he
  rw [eq] at hg
  exact clash (slope_order (pos y) hxy) (slope_order (pos z) hyz)
    (slope_order (pos w) hzw) nn hh (bill_ge w) hz' a b.1 b.2
    (by linarith only [eq,bill_ge y,bill_ge z,bill_ge w]) (slope_nonneg _) hg

theorem four_charges (x : Fin 4 → Data) {c d f : ℝ}
    (hf : 0 ≤ f) (fc : f ≤ c) (fd : f ≤ d)
    (hx : ∀ i, Controlled c d f (x i))
    (hr : ∑ i, (x i).r = 4+2*c)
    (hs : ∑ i, (x i).s = 4+2*d)
    (hp : ∑ i, (x i).p = 1+2*f) :
    target ≤ ∑ i, root (bill (x i)) := by
  let e := Tuple.sort (fun i => -bill (x i))
  have h (i j : Fin 4) (hij : i ≤ j) : bill (x (e j)) ≤ bill (x (e i)) :=
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -bill (x i)) hij)
  have row := (Equiv.sum_comp e (fun i => (x i).r)).trans hr
  have col := (Equiv.sum_comp e (fun i => (x i).s)).trans hs
  have point := (Equiv.sum_comp e (fun i => (x i).p)).trans hp
  rw [← Equiv.sum_comp e (fun i => root (bill (x i)))]
  rw [Fin.sum_univ_four] at row col point ⊢
  exact ordered _ _ _ _ hf fc fd (hx (e 0)) (hx (e 1)) (hx (e 2)) (hx (e 3))
    row col point (h 0 1 (by decide)) (h 1 2 (by decide)) (h 2 3 (by decide))

end CondensedFrontier.Lower
