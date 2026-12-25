import TwistCompatibility.Elliptic.Boundary.Decode
import TwistCompatibility.Elliptic.TwoOutput

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
open TwistCompatibility.Upstream
open TwistCompatibility.Upstream.Graph (Data A pair)

variable {k : ℕ} (D : Data F k) (f : Fin k → F)

def Witness (T : Profile) : Prop :=
  ∃ z : Fin k → F, ∃ s ∈ T, ∀ x ∈ 0 :: s, ∀ v : Fin k → Pair,
    Graph.row D.e v = colE x → Graph.row f v = colF x →
    (∀ i, D.C i (Graph.row (D.W i) v + D.e i • colH x + f i • colC x) =
      (A (D.s i) (D.e i) (z i)).mulVec (D.C i (v i))) → v = 0 ∧ x = 0

theorem avoidPlane (s : Codes) (h : s ∈ planes) : Witness D f [s] := by
  obtain ⟨P,hi,hr,hp⟩ := represent s h
  obtain ⟨z,hz⟩ := P.twoOutput D f hi hr
  refine ⟨z,s,by simp,?_⟩
  intro x hx v hE hF hs
  have hp' : ∃ p, (p = 0 → x = 0) ∧ represents P p x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨0,fun _ => rfl,by simp [represents,colE,colF,colH,colC,vec_zero]; decide +kernel⟩
    obtain ⟨p,hn,he⟩ := hp x hx
    exact ⟨p,fun he => (hn he).elim,he⟩
  obtain ⟨p,h0,he,hf,hh,hc⟩ := hp'
  have ht := hz p v ⟨hE.trans he.symm,hF.trans hf.symm⟩ (by
    intro i
    simpa only [Ports.site,Ports.input,hh,hc] using hs i)
  exact ⟨ht.1,h0 ht.2⟩

def linearTest (s : Codes) (l : Pair) (α β : F) : Prop :=
  ∀ x ∈ 0 :: s, (colE x = 0 ∨ colE x = l) ∧ colH x = α • colE x ∧
    colC x = β • colF x ∧ (colE x = 0 → colF x = 0 → x = 0)

def shiftedData (l : Pair) (α β : F) : Data F k where
  e := D.e
  s := D.s
  C := D.C
  line := l
  W := Matrix.of fun i j => D.W i j + D.e i * (α * D.e j) + f i * (β * f j)
  symp := D.symp
  reciprocity i j := by
    have h := D.reciprocity i j
    simp only [Matrix.of_apply]
    grind

theorem shifted_row (l : Pair) (α β : F) (v : Fin k → Pair) (i : Fin k) :
    Graph.row ((shiftedData D f l α β).W i) v =
      Graph.row (D.W i) v + D.e i • (α • Graph.row D.e v) + f i • (β • Graph.row f v) := by
  change Graph.row (D.W i + D.e i • (α • D.e) + f i • (β • f)) v = _
  rw [Ports.row_add_scalars, Ports.row_add_scalars, Ports.scale_row, Ports.scale_row,
    Ports.scale_row,Ports.scale_row]

theorem avoidLinear (T : Profile) (s : Codes) (hs : s ∈ T) (l : Pair) (α β : F)
    (ht : linearTest s l α β) : Witness D f T := by
  obtain ⟨z,hz⟩ := Frequency.universalBinary_closed k (shiftedData D f l α β)
  refine ⟨z,s,hs,?_⟩
  intro x hx v hE hF he
  obtain ⟨hl,hh,hc,h0⟩ := ht x hx
  have hv : v = 0 := by
    apply hz
    · rcases hl with h | h
      · exact ⟨0,hE.trans (h.trans (zero_smul _ l).symm)⟩
      · exact ⟨1,hE.trans (h.trans (one_smul _ l).symm)⟩
    intro i
    unfold Data.Satisfies
    rw [shifted_row,hE,hF,← hh,← hc]
    exact he i
  exact ⟨hv,h0 (by simp [← hE,hv,Graph.row]) (by simp [← hF,hv,Graph.row])⟩

end TwistCompatibility.Elliptic.Boundary
