import TutteFlowBoundaryPotentialSystems.TfbBonds
import TutteFlowBoundaryPotentialSystems.TfbTreePack

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Plane

abbrev Point := Fin 16
abbrev Class := Fin 11
abbrev Colour := Fin 4
abbrev Line := Class × Colour
abbrev Vertex := Point ⊕ Line
abbrev Flag := Class × Point

/-- Five parallel classes of the affine plane of order four. Copy each twice,
    then add one extra copy of the first class. -/
def pencil : Fin 5 → Point → Colour :=
  ![![0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3],
    ![0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3],
    ![0,1,2,3,1,0,3,2,2,3,0,1,3,2,1,0],
    ![0,1,2,3,2,3,0,1,3,2,1,0,1,0,3,2],
    ![0,1,2,3,3,2,1,0,1,0,3,2,2,3,0,1]]

def direction : Class → Fin 5 := ![0,0,1,1,2,2,3,3,4,4,0]

def tag (i : Class) (v : Point) : Colour := pencil (direction i) v

def incidence : Network Vertex Flag where
  src e := .inl e.2
  tgt e := .inr (e.1, tag e.1 e.2)

def members (l : Line) : Finset Point :=
  Finset.univ.filter fun v => tag l.1 v = l.2

theorem copies : ∀ j : Fin 5, ∃ a b : Class, a ≠ b ∧ direction a = j ∧ direction b = j := by
  decide +kernel

theorem width : ∀ j : Fin 5, ∀ c : Colour,
    (Finset.univ.filter (fun v : Point => pencil j v = c)).card = 4 := by
  decide +kernel

theorem on_line (l : Line) : (members l).card = 4 := width (direction l.1) l.2

set_option maxHeartbeats 1600000 in
theorem join : ∀ x y : Point, ∃ j : Fin 5, pencil j x = pencil j y := by
  decide +kernel

theorem simple : Thin incidence := by
  intro a b
  apply Finset.card_le_one.mpr
  rintro ⟨i,x⟩ he ⟨j,y⟩ hf
  simp only [spanEdges, incidence, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton] at he hf
  grind

def bit (x : Point) (l : Line) : ℕ := if tag l.1 x = l.2 then 1 else 0

def count (S : Finset Point) (l : Line) : ℕ := ∑ x ∈ S, bit x l

theorem count_card (S : Finset Point) (l : Line) :
    count S l = (S.filter (fun v => tag l.1 v = l.2)).card := by
  rw [count, Finset.card_filter]
  rfl

theorem count_le (S : Finset Point) (l : Line) : count S l ≤ S.card := by
  rw [count_card]
  exact Finset.card_filter_le _ _

theorem count_all (S : Finset Point) (l : Line) : count S l + count Sᶜ l = 4 := by
  rw [count, count, Finset.sum_add_sum_compl, ← count, count_card]
  exact on_line l

theorem degree (x : Point) : (∑ l : Line, bit x l) = 11 := by
  rw [Fintype.sum_prod_type]
  simp [bit, Class]

theorem count_total (S : Finset Point) : (∑ l, count S l) = 11 * S.card := by
  simp only [count]
  rw [Finset.sum_comm]
  simp [degree, mul_comm]

theorem two_lines (x y : Point) : 2 ≤ ∑ l : Line, bit x l * bit y l := by
  obtain ⟨j,eq⟩ := join x y
  obtain ⟨a,b,ne,ha,hb⟩ := copies j
  let l : Line := (a,pencil j y)
  let m : Line := (b,pencil j y)
  have h : l ≠ m := fun e => ne (congrArg Prod.fst e)
  have val : (∑ i ∈ ({l,m} : Finset Line), bit x i * bit y i) = 2 := by
    rw [Finset.sum_pair h]
    simp [bit,tag,l,m,ha,hb,eq]
  rw [← val]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem opposite (S : Finset Point) :
    2 * S.card * Sᶜ.card ≤ ∑ l, count S l * count Sᶜ l := by
  calc
    _ = ∑ _x ∈ S, ∑ _y ∈ Sᶜ, 2 := by simp; ring
    _ ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, ∑ l : Line, bit x l * bit y l :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => two_lines x y))
    _ = ∑ l, count S l * count Sᶜ l := by
      simp only [count, Finset.sum_mul_sum]
      rw [Finset.sum_comm (s := S) (t := Sᶜ), Finset.sum_comm (s := Finset.univ) (t := S),
          Finset.sum_comm (s := Sᶜ) (t := S)]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]

def points (X : Finset Vertex) : Finset Point := Finset.univ.filter (fun x => Sum.inl x ∈ X)
def lines (X : Finset Vertex) : Finset Line := Finset.univ.filter (fun l => Sum.inr l ∈ X)

theorem point_flip (X : Finset Vertex) : points Xᶜ = (points X)ᶜ := by
  ext x
  simp [points]

def crossing (X : Finset Vertex) (l : Line) : ℕ :=
  if l ∈ lines X then count (points X)ᶜ l else count (points X) l

theorem cut_formula (X : Finset Vertex) :
    (rim incidence X).card = ∑ l, crossing X l := by
  rw [rim, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_fiberwise Finset.univ (tag i)]
  apply Finset.sum_congr rfl
  intro c _
  have card (S : Finset Point) :
      count S (i,c) = ∑ x ∈ Finset.univ with tag i x = c, if x ∈ S then 1 else 0 := by
    rw [count_card, ← Finset.card_filter]
    congr 1
    ext x
    simp [and_comm]
  by_cases hc : Sum.inr (i,c) ∈ X
  · rw [crossing, ite_eq_left (by simpa [lines] using hc), card]
    apply Finset.sum_congr rfl
    intro x hx
    simp [points, incidence, (Finset.mem_filter.mp hx).2, hc]
  · rw [crossing, ite_eq_right (by simpa [lines] using hc), card]
    apply Finset.sum_congr rfl
    intro x hx
    simp [points, incidence, (Finset.mem_filter.mp hx).2, hc]

theorem wide_cut (X : Finset Vertex) (lo : 2 ≤ (points X).card)
    (hi : (points X).card ≤ 8) : 13 ≤ (rim incidence X).card := by
  have bound (l : Line) :
      count (points X) l * count (points X)ᶜ l ≤ 3 * crossing X l := by
    have tot := count_all (points X) l
    have le : count (points X) l ≤ 4 := by omega
    unfold crossing
    generalize count (points X) l = n at *
    interval_cases n <;> split <;> omega
  have h := (opposite (points X)).trans (Finset.sum_le_sum (fun l _ => bound l))
  rw [← Finset.mul_sum, ← cut_formula, Finset.card_compl, Fintype.card_fin] at h
  generalize (points X).card = n at *
  interval_cases n <;> omega

theorem narrow_cut (X : Finset Vertex) (hi : (points X).card ≤ 1) :
    11 * (points X).card + (4 - 2 * (points X).card) * (lines X).card ≤
      (rim incidence X).card := by
  have h (l : Line) : count (points X) l +
      (if l ∈ lines X then 4 - 2 * (points X).card else 0) ≤ crossing X l := by
    have := count_all (points X) l
    have := count_le (points X) l
    unfold crossing
    split <;> omega
  have bound := Finset.sum_le_sum (s := Finset.univ) fun l _ => h l
  rw [Finset.sum_add_distrib, count_total, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
      mul_comm (lines X).card, ← cut_formula] at bound
  exact bound

theorem nonempty_cut (X : Finset Vertex) (h : X.Nonempty) (hi : (points X).card ≤ 8) :
    4 ≤ (rim incidence X).card := by
  by_cases lo : 2 ≤ (points X).card
  · exact (by decide : 4 ≤ 13).trans (wide_cut X lo hi)
  have low := narrow_cut X (by omega)
  obtain ⟨v,hv⟩ := h
  rcases v with x | l
  · have hp := Finset.card_pos.mpr (show (points X).Nonempty from ⟨x,by simp [points,hv]⟩)
    omega
  · have hp := Finset.card_pos.mpr (show (lines X).Nonempty from ⟨l,by simp [lines,hv]⟩)
    by_cases z : (points X).card = 0
    · rw [z] at low
      omega
    · omega

theorem edge_cut (X : Finset Vertex) (h : (spanEdges incidence X).Nonempty)
    (hi : (points X).card ≤ 8) : 13 ≤ (rim incidence X).card := by
  by_cases lo : 2 ≤ (points X).card
  · exact wide_cut X lo hi
  obtain ⟨e,he⟩ := h
  obtain ⟨_,hx,hl,_⟩ := Finset.mem_filter.mp he
  have xp := Finset.card_pos.mpr (show (points X).Nonempty from
    ⟨e.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
  have lp := Finset.card_pos.mpr (show (lines X).Nonempty from
    ⟨(e.1,tag e.1 e.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩)
  have low := narrow_cut X (by omega)
  rw [show (points X).card = 1 by omega] at low
  omega

theorem connected : EdgeConnected incidence 4 := by
  rintro p ⟨u,hu⟩ ⟨v,hv⟩
  let X := Finset.univ.filter (fun a => p a = true)
  have eq : cut incidence p = (rim incidence X).card := by
    rw [cut, rim, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p (incidence.src e) <;> cases p (incidence.tgt e) <;> decide
  rw [eq]
  by_cases hi : (points X).card ≤ 8
  · exact nonempty_cut X ⟨u, by simp [X,hu]⟩ hi
  · rw [← rim_flip]
    exact nonempty_cut Xᶜ ⟨v, by simp [X,hv]⟩
      (by rw [point_flip, Finset.card_compl, Fintype.card_fin]; omega)

theorem all_essential (X : Finset Vertex) (h : Essential incidence X) :
    13 ≤ (rim incidence X).card := by
  by_cases hi : (points X).card ≤ 8
  · exact edge_cut X h.1 hi
  · rw [← rim_flip]
    exact edge_cut Xᶜ h.2 (by rw [point_flip, Finset.card_compl, Fintype.card_fin]; omega)

theorem gap : Gap incidence 0 13 := fun X h _ => all_essential X h.1

theorem point_degree (x : Point) : deg incidence (.inl x) = 11 := by
  have pt : points {Sum.inl x} = {x} := by ext; simp [points]
  rw [deg, cut_formula]
  simp [crossing, lines, pt, count, degree]

theorem line_degree (l : Line) : deg incidence (.inr l) = 4 := by
  have pt : points {Sum.inr l} = ∅ := by ext; simp [points]
  have vals (a : Line) : crossing {Sum.inr l} a = if a = l then 4 else 0 := by
    rw [crossing, pt]
    have all := count_all ∅ a
    have z : count ∅ a = 0 := by simp [count]
    rw [z,zero_add] at all
    simp only [all,z]
    simp [lines]
  rw [deg,cut_formula]
  simp [vals]

theorem at_thirteen : ∃ X, Essential incidence X ∧ (rim incidence X).card = 13 := by
  let l : Line := (0,0)
  let X : Finset Vertex := {Sum.inl 0, Sum.inr l}
  have hX : Essential incidence X := by
    constructor
    · exact ⟨(0,0), by decide +kernel⟩
    · exact ⟨(1,1), by decide +kernel⟩
  refine ⟨X,hX,?_⟩
  have pt : points X = {0} := by ext; simp [X,points]
  have lt : lines X = {l} := by ext; simp [X,lines]
  have val (a : Line) : crossing X a = count (points X) a + if a = l then 2 else 0 := by
    simp only [crossing,lt,Finset.mem_singleton]
    by_cases h : a = l
    · subst a
      have one : count (points X) l = 1 := by
        rw [pt, count_card]
        decide +kernel
      have := count_all (points X) l
      simp only [↓reduceIte]
      omega
    · simp [h]
  rw [cut_formula]
  simp only [val, Finset.sum_add_distrib, count_total, pt, Finset.card_singleton]
  simp

theorem least_bond : ∃ X, EssentialBond incidence X ∧ (rim incidence X).card = 13 := by
  obtain ⟨X,hX,n⟩ := at_thirteen
  obtain ⟨Y,hY,le⟩ := extract_bond connected X hX
  exact ⟨Y,hY,le_antisymm (le.trans n.le) (all_essential Y hY.1)⟩

theorem partition_size {V E : Type} [Fintype E] [Fintype V] (A : E → Finset V)
    (h : PartitionBound A 3) : 3 * (Fintype.card V - 1) ≤ Fintype.card E := by
  exact (h V id Function.surjective_id).trans (Finset.card_le_univ _)

theorem size : Fintype.card Flag = 176 ∧ 3 * (Fintype.card Vertex - 1) = 177 := by
  simp [Flag,Vertex,Class,Point,Line,Colour]

theorem no_three_trees : ¬TreePack incidence.src incidence.tgt 3 := by
  intro h
  have bad := partition_size _ (Packing.pack_implies_bound incidence h)
  rw [size.1,size.2] at bad
  contradiction

theorem no_pair_bound (A : Line → Finset Point) : ¬PartitionBound A 3 := by
  intro h
  have := partition_size _ h
  simp [Point,Line,Class,Colour] at this

/-- Each replacement of a whole four-star by one selected pair removes a vertex
    and three edges. Neither partial nor complete replacement erases the deficit. -/
theorem deficit (s : ℕ) (hs : s ≤ 44) :
    Fintype.card Flag - 3*s + 1 = 3 * (Fintype.card Vertex - s - 1) := by
  rw [size.1]
  have := size.2
  omega

end Plane

end Tfb
