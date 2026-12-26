import CondensedZenith.LowerDirection

/-! A finite separation certificate for the unrestricted four-coordinate problem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Finset
open scoped Classical

def startPlanes : Finset Plane :=
  {⟨![1,-1,0,0],0⟩,⟨![0,1,-1,0],0⟩,⟨![0,0,1,-1],0⟩,⟨![0,0,0,1],23/10⟩,
    ⟨![1,1,1,1],mass Z⟩}

lemma startFeasible (m : Vec) :
    feasible startPlanes m ↔
      0 ≤ m 0-m 1 ∧ 0 ≤ m 1-m 2 ∧ 0 ≤ m 2-m 3 ∧ 23/10 ≤ m 3 ∧ mass Z ≤ ∑ i, m i := by
  simp [feasible,startPlanes,pairing,Fin.sum_univ_four,sub_eq_add_neg,add_comm]

lemma positivePlanes {P : Finset Plane} (hs : startPlanes ⊆ P)
    (m : Vec) (h : feasible P m) (i : I) : 0 < m i := by
  obtain ⟨a,b,c,d,_⟩ := (startFeasible m).mp (fun f hf => h f (hs hf))
  fin_cases i <;> norm_num <;> linarith only [a,b,c,d]

def masses (x y : I → Vec) : Vec := fun i => bill (x i) (y i)

lemma frameTotal {x y : I → Vec} (h : frame x y) : mass Z ≤ ∑ i, masses x y i := by
  let A (i j k : I) := wt i*x k i*(wt j*y k j)
  have he (i j : I) : Z i j = ∑ k, A i j k := by
    rw [Z,Matrix.of_apply,← h i j,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by unfold A; ring
  have hb : mass Z ≤ ∑ i, ∑ j, ∑ k, |A i j k| := by
    unfold mass
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [he]
    exact abs_sum_le_sum_abs _ _
  apply hb.trans_eq
  have aux (i : I) : (∑ j, ∑ k, |A i j k|) = ∑ k, ∑ j, |A i j k| := sum_comm
  simp_rw [aux]
  rw [sum_comm]
  rfl

lemma startFrame {x y : I → Vec} (h : frame x y) (ho : Antitone (masses x y)) :
    feasible startPlanes (masses x y) := by
  rw [startFeasible]
  exact ⟨sub_nonneg.mpr (ho (by decide : (0:I) ≤ 1)),sub_nonneg.mpr (ho (by decide : (1:I) ≤ 2)),
    sub_nonneg.mpr (ho (by decide : (2:I) ≤ 3)),minBill h _,frameTotal h⟩

/-- A split compares just two coordinates. Each cut is checked on the signed
rectangles admitted by the current region. -/
inductive Tree where
  | leaf
  | add (z : Test) (child : Tree)
  | fork (g : Gate) (west east : Tree)

def inspect (T : ℝ) (R : Region) (P : Finset Plane) : Tree → Prop
  | .leaf => ∀ m, feasible P m → isolated P m → T ≤ ∑ i, root (m i)
  | .add z child => authorized R z ∧ inspect T R (insert (cut z) P) child
  | .fork g west east => inspect T (restrict R g true) P west ∧
      inspect T (restrict R g false) P east

theorem sound {T : ℝ} {R : Region} {P : Finset Plane} {tree : Tree}
    {x y : I → Vec} (hf : frame x y) (hR : covers R x y)
    (hs : startPlanes ⊆ P) (hm : feasible P (masses x y)) (h : inspect T R P tree) :
    T ≤ ∑ i, root (masses x y i) := by
  induction tree generalizing R P with
  | leaf =>
    rw [inspect] at h
    exact vertexPrice hm (positivePlanes hs) h
  | add z child ih =>
    rw [inspect] at h
    refine ih hR (hs.trans (subset_insert (cut z) P)) ?_ h.2
    intro f hh
    rcases mem_insert.mp hh with rfl|h'
    · exact validCut hf hR h.1
    exact hm _ h'
  | fork g west east ih ik =>
    rw [inspect] at h
    rcases branch g hR with hw|he
    · exact ih hw hs hm h.1
    exact ik he hs hm h.2

def floorPrice : ℝ := 764979385800/10^11
def approved (tree : Tree) := inspect floorPrice whole startPlanes tree

/-- The finite checks are input to this continuous and countable argument. -/
theorem seriesFromTree {tree : Tree} (h : approved tree) {s b : ℝ} (hr : Rep Z s b) :
    floorPrice ≤ s := by
  rcases le_total s capRoot with hs|hs
  · obtain ⟨x,y,hf,ho,_,hc⟩ := problem hr hs
    exact (sound hf (allCovered x y) (Finset.Subset.refl _) (startFrame hf ho) h).trans hc
  exact (show floorPrice ≤ capRoot by norm_num [floorPrice,capRoot]).trans hs

theorem operatorFromTree {tree : Tree} (h : approved tree) :
    CondensedDeep.Exceeds (103403125/10^8) := by
  refine CondensedApex.Lower.test_four (w := wt) (u := wt) (N := Z) (S := floorPrice)
    (fun i => (wtPos i).le) (fun i => (wtPos i).le) (fun _ _ => rfl)
    (fun _ hr => seriesFromTree h hr) (by norm_num) ?_
  have he (i : I) : Real.sqrt (wt i) = rad i := Real.sqrt_sq (radPos i).le
  norm_num [he,rad,Fin.sum_univ_four,floorPrice]

end CondensedZenith.Anisotropic
