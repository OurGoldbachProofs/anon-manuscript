import TwistCompatibility.Upstream.FourierBlock
import TwistCompatibility.Upstream.PointCountProof
import TwistCompatibility.Elliptic.Boundary.TangentFrequency

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine

open Matrix
open scoped Classical
open TwistCompatibility.Upstream.Frequency

/-- With the pivot frequencies fixed, the mixed phase is described by
these matrices. There are g independent upper constraints and m free
lower sites. Neither index is required to be positive. -/
structure Family (K : Type) [Field K] (n m g l : ℕ) where
  G : Matrix (Fin n) (Fin n) K
  L : Matrix (Fin l) (Fin n) K
  H : Matrix (Fin l) (Fin n) K
  N : Matrix (Fin m) (Fin n) K
  B : Matrix (Fin m) (Fin n) K
  U : Matrix (Fin m) (Fin n) K
  Y : Matrix (Fin g) (Fin n) K
  independent : LinearIndependent K Y.row
  cx : Col K g
  cy : Col K g
  bx : Col K m
  by' : Col K m
  a : Col K n → Col K m
  b : Col K n → Col K m

namespace Family
variable {K : Type} [Field K] {n m g l d r : ℕ} (A : Family K n m g l)

def M (t : Col K n) := Tangent.upper A.G A.L A.H t

def D (t : Col K n) (w : Col K m) :=
  A.N * diagonal t + diagonal w * A.B + A.U

def C (p : Freq K n m) := fromRows A.Y (A.D p.1 p.2)

def ax (p : Freq K n m) := Sum.elim A.cx (A.a p.1 + diagonal p.2 *ᵥ A.bx)
def ay (p : Freq K n m) := Sum.elim A.cy (A.b p.1 + diagonal p.2 *ᵥ A.by')

def border (p : Freq K n m) :=
  fromBlocks (A.M p.1) (A.C p)ᵀ (A.C p) 0

def active (p : Freq K n m) : Prop :=
  ∃ x y, A.C p *ᵥ x = A.ax p ∧ A.C p *ᵥ y = A.ay p ∧
    ∀ j, (A.B *ᵥ x) j ≠ A.bx j ∨ (A.B *ᵥ y) j ≠ A.by' j

def stratum (d r : ℕ) (p : Freq K n m) : Prop :=
  (A.C p).rank = g + d ∧ (A.border p).rank = 2*(g+d) + r ∧ A.active p

def rows (I : Finset (Fin m)) : Fin g ⊕ ↥I → Fin g ⊕ Fin m :=
  Sum.map id Subtype.val

def selected (p : Freq K n m) (I : Finset (Fin m)) : Prop :=
  LinearIndependent K ((A.C p).submatrix (rows I) id).row

theorem rows_inj (I : Finset (Fin m)) : Function.Injective (rows (g := g) I) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩

theorem select (p : Freq K n m) :
    ∃ I : Finset (Fin m), (A.C p).rank = g + I.card ∧ A.selected p I := by
  let c := (A.C p).row
  have h0 : LinearIndepOn K c (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact A.independent
  obtain ⟨s, _, hs, hsp, hli⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  let I := Finset.univ.filter (fun i : Fin m => Sum.inr i ∈ s)
  have hI (i : Fin m) : i ∈ I ↔ Sum.inr i ∈ s := by simp [I]
  let j := rows (g := g) I
  have he : Set.range j = s := by
    ext i
    constructor
    · rintro ⟨k|k, rfl⟩
      · exact hs (Set.mem_range_self k)
      · exact (hI _).mp k.property
    · intro hi
      cases i with
      | inl k => exact ⟨.inl k, rfl⟩
      | inr k => exact ⟨.inr ⟨k,(hI _).mpr hi⟩,rfl⟩
  have hind : LinearIndependent K (c ∘ j) :=
    (linearIndepOn_range_iff (rows_inj I) c).mp (he.symm ▸ hli)
  refine ⟨I, ?_, hind⟩
  have hspan : Submodule.span K (Set.range c) = Submodule.span K (Set.range (c ∘ j)) := by
    rw [Set.range_comp,he]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rwa [Set.image_univ] at hsp
    · exact Submodule.span_mono (Set.image_subset_range c s)
  rw [rank_eq_finrank_span_row,hspan,finrank_span_eq_card hind,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]

variable {p q : Freq K n m} {I : Finset (Fin m)}

theorem extend_eq (hp : A.stratum d r p) (hi : I.card = d) (hs : A.selected p I)
    {x : Col K n} {v : Fin g ⊕ Fin m → K}
    (he : ∃ y, A.C p *ᵥ y = v)
    (h : ∀ i, (A.C p *ᵥ x) (rows I i) = v (rows I i)) :
    A.C p *ᵥ x = v := by
  obtain ⟨y,rfl⟩ := he
  have hr : ((A.C p).submatrix (rows I) id).rank = (A.C p).rank := by
    rw [hp.1]
    simpa [hi] using (LinearIndependent.rank_matrix
      (M := (A.C p).submatrix (rows I) id) hs)
  have ht := Pencil.span_of_rank (A.C p) (rows I) hr
  ext j
  have hj : (A.C p).row j ∈ Submodule.span K (Set.range ((A.C p).row ∘ rows I)) := by
    rw [ht]
    exact Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hj
  change (A.C p).row j ⬝ᵥ x = (A.C p).row j ⬝ᵥ y
  rw [← hu,sum_dotProduct,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_dotProduct,smul_dotProduct]
  exact congrArg (u i • ·) (h i)

theorem unique_coordinate (t : Col K n) (w w' b c : Col K m) (x : Col K n)
    (h : A.D t w *ᵥ x = c + diagonal w *ᵥ b)
    (h' : A.D t w' *ᵥ x = c + diagonal w' *ᵥ b)
    (j : Fin m) (hb : (A.B *ᵥ x) j ≠ b j) : w j = w' j := by
  have e := congrFun h j
  have e' := congrFun h' j
  simp only [D, add_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal] at e e'
  apply mul_right_cancel₀ (sub_ne_zero.mpr hb)
  linear_combination e - e'

theorem unique (hp : A.stratum d r p) (hq : A.stratum d r q)
    (hi : I.card = d) (hs : A.selected p I) (ht : p.1 = q.1)
    (hw : ∀ i : ↥I, p.2 i = q.2 i) : p = q := by
  rcases p with ⟨t,w⟩
  rcases q with ⟨t',w'⟩
  change t = t' at ht
  subst t'
  let p := (t,w)
  let q := (t,w')
  have hw' (i : ↥I) : w i = w' i := hw i
  have hc : (A.C p).submatrix (rows I) id = (A.C q).submatrix (rows I) id := by
    ext (i|i) j
    · rfl
    · simp [C,p,q,rows,D,diagonal_mul,hw']
  have hq' : A.selected q I := by rw [selected,← hc]; exact hs
  obtain ⟨x,y,hx,hy,hn⟩ := hp.2.2
  obtain ⟨u,v,hu,hv,_⟩ := hq.2.2
  have transfer (z : Col K n) (r s : Fin g ⊕ Fin m → K)
      (hz : A.C p *ᵥ z = r) (he : ∃ a, A.C q *ᵥ a = s)
      (eq : ∀ i, r (rows I i) = s (rows I i)) : A.C q *ᵥ z = s := by
    apply A.extend_eq hq hi hq' he
    intro i
    rw [← eq,← hz]
    exact congrArg (fun M => M i ⬝ᵥ z) hc.symm
  have hx' := transfer x _ _ hx ⟨u,hu⟩ (by
    rintro (i|i)
    · rfl
    · simp [ax,rows,mulVec_diagonal,hw'])
  have hy' := transfer y _ _ hy ⟨v,hv⟩ (by
    rintro (i|i)
    · rfl
    · simp [ay,rows,mulVec_diagonal,hw'])
  refine Prod.ext rfl ?_
  funext j
  exact (hn j).elim (A.unique_coordinate t w w' A.bx (A.a t) x
    (funext fun i => congrFun hx (.inr i)) (funext fun i => congrFun hx' (.inr i)) j)
    (A.unique_coordinate t w w' A.by' (A.b t) y
    (funext fun i => congrFun hy (.inr i)) (funext fun i => congrFun hy' (.inr i)) j)

end Family
end TwistCompatibility.Elliptic.Boundary.EqNine
