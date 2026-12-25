import TwistCompatibility.Genus2.Family.Inputs
import TwistCompatibility.Genus2.Family.Pullback

namespace TwistCompatibility.Genus2.Curves.Pullback

open LinearMap
local notation "𝔹" => ZMod 2

theorem entry {E : Curve} {l : List Chart} (hc : cover E l = true)
    (hv : validated E l = true) (p : ℕ) (hp : p ∈ places E.old) (z : ℕ) (hz : z < codes p) :
    ∃ c ∈ l, c.p = p ∧ scalar p c.d = z ∧ localRows l p z = c.rows ∧ LocalBasis E c := by
  have h := hc
  simp only [cover,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  let v := l.filter fun t => t.p == p
  have hs : v.map (fun t => scalar p t.d) = List.range (codes p) := h.2 p hp
  have hl : v.length = codes p := by simpa using congrArg List.length hs
  have hlt : z < v.length := hl.symm ▸ hz
  obtain ⟨hc', hp'⟩ := List.mem_filter.mp (List.getElem_mem hlt)
  refine ⟨v[z],hc',beq_iff_eq.mp hp',?_,?_,local_basis hc hv hc'⟩
  · have he := congrArg (fun l : List ℕ => l[z]?) hs
    simpa [List.getElem?_eq_getElem, hlt, hz] using he
  · change ((v.map Chart.rows)[z]?).getD [] = _
    simp [hlt]

def cut (n : ℕ) (x : Word) : Fin n → 𝔹 := fun i => x i.val

theorem cut_surjective (n : ℕ) : Function.Surjective (cut n) := by
  intro x
  exact ⟨fun i => if h : i < n then x ⟨i,h⟩ else 0, by ext; simp [cut]⟩

theorem kernel_iff (n : ℕ) (l : List ℕ) (x : Word) :
    cut n x ∈ ker (matrix n l).mulVecLin ↔ ∀ r ∈ l, pairing n r x = 0 := by
  rw [mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro h r hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    rw [← pairing_dot]
    exact h i
  · intro h i
    change bits n (l.get i) ⬝ᵥ (fun j => x j.val) = 0
    rw [pairing_dot]
    exact h _ (List.get_mem l i)

theorem local_iff {E : Curve} {l : List Chart} (hc : cover E l = true)
    (hv : validated E l = true) (p : ℕ) (hp : p ∈ places E.old)
    (z : ℕ) (hz : z < codes p) (x : Word) :
    cut (2*half p) x ∈ rowSpace _ (localRows l p z) ↔
      ∀ r ∈ localRows l p z, pairing (2*half p) (dual p r) x = 0 := by
  obtain ⟨c,_,rfl,_,he,hb⟩ := entry hc hv p hp z hz
  rw [he, hb.2.2.2.2,kernel_iff]
  simp

theorem length_eq (ps : List ℕ) : (sources ps).length = ps.length + 2 := by simp [sources]

/-- Each packed equation evaluates a local Hilbert dual on the localized vector. -/
theorem projected {E : Curve} {ps : List ℕ} (h : prepared E ps = true)
    {p : ℕ} (hp : p ∈ places ps) (r : ℕ) (x : Word) :
    pairing (4*(ps.length+2)) (project ps p r) x =
      pairing (2*half p) (dual p r) (localVector p (sources ps) x) := by
  simp only [prepared,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← length_eq]
  exact pullback p (dual p r) (sources ps) x (h p hp).2

/-- The kernel of the projected rows is the kernel of the direct sum of local
quotient maps. Its source has four coordinates per signed prime generator. -/
def QuotientKernel (ps : List ℕ) (l : List Chart) (key : ℕ → ℕ) (M : List ℕ) : Prop :=
  ∀ x : Word, cut (4*(ps.length+2)) x ∈ ker (matrix _ M).mulVecLin ↔
    ∀ p ∈ places ps, cut (2*half p) (localVector p (sources ps) x) ∈
      rowSpace _ (localRows l p (key p))

theorem quotient_equivalence {E : Curve} {l : List Chart} (hc : cover E l = true)
    (hv : validated E l = true) {ps : List ℕ} (h : prepared E ps = true)
    (key : ℕ → ℕ) (hk : ∀ p ∈ places ps, key p < codes p) :
    QuotientKernel ps l key (rows ps l key) := by
  have h' := h
  simp only [prepared,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem] at h'
  intro x
  rw [kernel_iff]
  constructor
  · intro hx p hp
    rw [local_iff hc hv p (h' p hp).1 _ (hk p hp)]
    intro r hr
    rw [← projected h hp]
    exact hx _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem hr⟩)
  · intro hx r hr
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    rw [projected h hp]
    exact (local_iff hc hv p (h' p hp).1 _ (hk p hp) _).mp (hx p hp) s hs

theorem key_bound (ps : List ℕ) (z p : ℕ) : binaryKey ps z p < codes p := by
  have hm (a : ℕ) : a &&& 1 < 2 := Nat.and_lt_two_pow (n := 1) _ (by decide)
  have hn (a : ℕ) : a &&& 3 < 4 := Nat.and_lt_two_pow (n := 2) _ (by decide)
  unfold binaryKey codes
  split
  · exact hm _
  split
  · exact (hn _).trans (by decide)
  · exact (hm _).trans (by decide)

def ExactModel (E : Curve) (l : List Chart) : Prop :=
  (∀ z, QuotientKernel E.active l (binaryKey E.active z) (binaryRows E l z)) ∧
  (∀ t : ℤ, t.natAbs ∈ 1 :: 2 :: E.old →
    QuotientKernel E.old l (fun p => scalar p t) (rows E.old l fun p => scalar p t))

theorem exact_model {E : Curve} {l : List Chart} (hc : cover E l = true)
    (hv : validated E l = true) (h : complete E = true) : ExactModel E l := by
  simp only [complete,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨fun z => quotient_equivalence hc hv h.1.2 _ (fun p _ => key_bound _ z p),?_⟩
  intro t ht
  apply quotient_equivalence hc hv h.1.1
  intro p hp
  have hw := h.2 p hp t.natAbs ht
  rcases Int.natAbs_eq_iff.mp (show t.natAbs = t.natAbs from rfl) with he|he
  · exact (congrArg (fun u => scalar p u) he).trans_lt hw.1
  · exact (congrArg (fun u => scalar p u) he).trans_lt hw.2

theorem models :
    ExactModel CurveH.model CurveH.charts ∧ ExactModel CurveG.model CurveG.charts ∧
    ExactModel CurveD.model CurveD.charts ∧ ExactModel CurveF.model CurveF.charts :=
  ⟨exact_model CurveH.charts_valid CurveH.verified inputs.1,
    exact_model CurveG.charts_valid CurveG.verified inputs.2.1,
    exact_model CurveD.charts_valid CurveD.verified inputs.2.2.1,
    exact_model CurveF.charts_valid CurveF.verified inputs.2.2.2⟩

end TwistCompatibility.Genus2.Curves.Pullback
